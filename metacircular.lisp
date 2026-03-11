(defun create-env (syms vals enclosing)
  (let ((table (make-hash-table :test #'equal))
	(index 0))
    (dolist (x syms)
      (setf (gethash x table) (nth index vals))
      (incf index))
    (list table enclosing)))

(defparameter *primitives* '())
(defparameter *syntactic-forms* '())
(defparameter *global-env* (create-env '(t nil) '(t nil) nil))

(defun env-frames (env)
  (car env))

(defun enclosing-env (env)
  (cadr env))

(defun get-primitive (sym)
  (let ((result (car (member-if #'(lambda (frame)
				    (equal (car frame) sym))
				*primitives*))))
    (if result
	(cadr result)
	nil)))

(defun add-frame (sym val env)
  (setf (gethash sym (env-frames env)) val))

(defun get-binding (sym env)
  (if (not (null env))
      (let ((here (gethash sym (env-frames env))))
	(if here here
	    (get-binding sym (enclosing-env env))))
      nil))

(defun bind (sym val env)
  (if (not (null env))
      (setf (gethash sym (env-frames env)) val)
      nil))

(defun add-syntactic-form-entry (tag pred eval-rule)
  (setf *syntactic-forms*
	`(,@*syntactic-forms* (,tag ,pred ,eval-rule))))

(defun syntactic-form-predicate (form)
  (cadr form))

(defun syntactic-form-eval-rule (form)
  (caddr form))

(defun query-exp (exp)
  (labels ((inner (remaining)
	     (cond ((null remaining) nil)
		   ((funcall (syntactic-form-predicate (car remaining)) exp)
		    (car remaining))
		   (t (inner (cdr remaining))))))
    (inner *syntactic-forms*)))

(defun eval-here (exp env)
  (let ((type (query-exp exp)))
    (if type
	(funcall (syntactic-form-eval-rule type) exp env))))

(defun add-primitive (symbol application)
  (push (list symbol application) *primitives*))

(defun apply-here (fun args)
  (cond ((closure? fun)
	 (eval-here (closure-body fun)
		    (create-env (closure-params fun)
				args
				(closure-env fun))))
	(t (apply (get-primitive fun)
		  args))))

(defun number? (form)
  (and (atom form)
       (numberp form)))

(defun eval-number (form env)
  form)

(defun symbol? (form)
  (and (not (listp form))
       (symbolp form)))

(defun eval-symbol (form env)
  (get-binding form env))

(defun function-definition? (form)
  (and (listp form)
       (equal (car form) 'define)
       (>= (length form) 2)
       (listp (cadr form))))

(defun function-definition-name (form)
  (caadr form))

(defun function-definition-params (form)
  (cdadr form))

(defun function-definition-body (form)
  (cddr form))

(defun function-definition->definition (form)
  `(define ,(function-definition-name form)
	(lambda ,(function-definition-params form)
	  ,@(function-definition-body form))))

(defun eval-function-definition (form env)
  (eval-here (function-definition->definition form)
	     env))

(defun definition? (form)
  (and (listp form)
       (equal (car form) 'define)))

(defun definition-symbol (form)
  (cadr form))

(defun definition-value (form)
  (caddr form))

(defun eval-definition (form env)
  (bind (definition-symbol form)
	(eval-here (definition-value form) env)
	env)
  (definition-symbol form))

(defun lambda-exp? (form)
  (and (listp form)
       (equal (car form) 'lambda)))

(defun lambda-params (form)
  (cadr form))

(defun lambda-body (form)
  (cddr form))

(defun eval-lambda (form env)
  (make-closure form env))

(defun make-closure (form env)
  (list 'closure (list (lambda-params form)
		       `(begin ,@(lambda-body form)))
	env))

(defun closure? (form)
  (and (listp form)
       (equal (car form) 'closure)
       (= (length form) 3)))

(defun closure-env (form)
  (caddr form))

(defun closure-params (form)
  (caadr form))

(defun closure-body (form)
  (cadadr form))

(defun let-exp? (form)
  (and (listp form)
       (equal (car form) 'let)
       (>= (length form) 2)))

(defun let-clauses (form)
  (cadr form))

(defun let-body (form)
  (cddr form))

(defun let-syms (form)
  (mapcar #'car (let-clauses form)))

(defun let-vals (form)
  (mapcar #'cadr (let-clauses form)))

(defun let->lambda (form)
  `((lambda ,(let-syms form)
      ,@(let-body form))
    ,@(let-vals form)))

(defun eval-let (form env)
  (eval-here (let->lambda form) env))

(defun begin-exp? (form)
  (and (listp form)
       (equal (car form) 'begin)))

(defun begin-exps (form)
  (cdr form))

(defun begin-first-exp (form)
  (car form))

(defun begin-last-exp? (form)
  (null (cdr form)))

(defun eval-begin (form env)
  (let ((ret nil))
    (dolist (exp (begin-exps form) ret)
      (setf ret (eval-here exp env)))))

(defun if-exp? (form)
  (and (listp form)
       (equal (car form) 'if)
       (> (length form) 2)
       (< (length form) 5)))

(defun if-pred (form)
  (cadr form))

(defun if-cons (form)
  (caddr form))

(defun if-alt (form)
  (cadddr form))

(defun eval-if (form env)
  (if (true-exp? (eval-here (if-pred form) env))
      (eval-here (if-cons form) env)
      (if (= (length form) 4)
	  (eval-here (if-alt form) env)
	  nil)))

(defun cond-exp? (form)
  (and (listp form)
       (equal (car form) 'cond)
       (>= (length form) 2)))

(defun cond-clauses (form)
  (cdr form))

(defun cond-clause-pred (form)
  (car form))

(defun cond-clause-cons (form)
  (cadr form))

(defun cond-last-clause (form)
  (null (cdr form)))

(defun else-clause (form)
  (equal (car form) 'else))

(defun eval-cond (form env)
  (labels ((inner (clauses)
	     (cond ((null clauses)
		    nil)
		   ((or (else-clause (car clauses))
			(eval-here (cond-clause-pred (car clauses)) env))
		    (eval-here (cond-clause-cons (car clauses)) env))
		   (t (inner (cdr clauses))))))
    (inner (cond-clauses form))))

(defun combination? (form)
  (and (listp form)
       (>= (length form) 1)))

(defun combination-function (form)
  (car form))

(defun combination-arguments (form)
  (cdr form))

(defun eval-combination (form env)
  (apply-here (eval-here (combination-function form) env)
	      (mapcar #'(lambda (exp) (eval-here exp env))
		      (combination-arguments form))))

(defun primitive? (form)
  (get-primitive form))

(defun true-exp? (form)
  (not (false-exp? form)))

(defun false-exp? (form)
  (null form))

(defun eval-false (form env)
  nil)

(defun quoted? (form)
  (and (listp form)
       (= (length form) 2)
       (equal (car form) 'quote)))

(defun eval-quote (form env)
  (cadr form))

(defun set-exp? (form)
  (and (listp form)
       (= (length form) 3)
       (equal (car form) 'set!)))

(defun set-exp-symbol (form)
  (cadr form))

(defun set-exp-value (form)
  (caddr form))

(defun eval-set-exp (form env)
  (cond ((null env) nil)
	((get-binding (set-exp-symbol form) env)
	 (bind (set-exp-symbol form)
	       (eval-here (set-exp-value form) env)
	       env))
	(t (eval-set-exp form (enclosing-env env)))))

(add-primitive 'cons
	       #'(lambda (x y)
		   (cons x y)))
(add-primitive 'car
	       #'(lambda (x) (car x)))
(add-primitive 'cdr
	       #'(lambda (x) (cdr x)))
(add-primitive 'atom
	       #'(lambda (x) (atom x)))
(add-primitive 'eq?
	       #'(lambda (x y) (eq x y)))
(add-primitive 'list #'list)
(add-primitive 'append #'append)
(add-primitive 'null #'false-exp?)

(add-primitive '+
	       #'(lambda (x y)
		   (+ x y)))
(add-primitive '-
	       #'(lambda (x y)
		   (- x y)))
(add-primitive '*
	       #'(lambda (x y)
		   (* x y)))
(add-primitive '/
	       #'(lambda (x y)
		   (/ x y)))

(add-primitive 'even?
	       #'(lambda (x)
		   (evenp x)))
(add-primitive 'odd?
	       #'(lambda (x)
		   (oddp x)))
(add-primitive '<
	       #'(lambda (x y)
		   (< x y)))
(add-primitive '>
	       #'(lambda (x y)
		   (> x y)))
(add-primitive '=
	       #'(lambda (x y)
		   (= x y)))


(add-primitive 'quit
	       #'(lambda ()
		   (quit)))

(add-syntactic-form-entry 'quoted #'quoted? #'eval-quote)
(add-syntactic-form-entry 'primitive #'primitive? #'(lambda (x env) x))
(add-syntactic-form-entry 'number #'number? #'eval-number)
(add-syntactic-form-entry 'symbol #'symbol? #'eval-symbol)
(add-syntactic-form-entry 'begin-exp #'begin-exp? #'eval-begin)	  
(add-syntactic-form-entry 'if-exp #'if-exp? #'eval-if)
(add-syntactic-form-entry 'cond-exp #'cond-exp? #'eval-cond)
(add-syntactic-form-entry 'function-definition #'function-definition? #'eval-function-definition)
(add-syntactic-form-entry 'definition #'definition? #'eval-definition)
(add-syntactic-form-entry 'set-exp #'set-exp? #'eval-set-exp)
(add-syntactic-form-entry 'lambda #'lambda-exp? #'eval-lambda)
(add-syntactic-form-entry 'closure #'closure? #'(lambda (x env) x))
(add-syntactic-form-entry 'let-exp #'let-exp? #'eval-let)
(add-syntactic-form-entry 'combination #'combination? #'eval-combination)
(add-syntactic-form-entry 'true-exp #'true-exp? #'(lambda (x env) x))
(add-syntactic-form-entry 'false-exp #'false-exp? #'eval-false)

(defun metacircular ()
  (format t "~&Metacircular evaluator for subset of Scheme.")
  (format t "~&GNU GPLv3")
  (format t "~&Copyright (C) Ali Mohamed Ali, 2026~%~%")
  (metacircular-loop))

(defun metacircular-loop ()
  (format t "~&>")
  (let* ((input (read))
	 (result (eval-here input *global-env*)))
    (if (closure? result)
	(print `(lambda ,(closure-params result)
		  ,@(cdr (closure-body result))))
	(print result)))
  (metacircular-loop))

(metacircular)
