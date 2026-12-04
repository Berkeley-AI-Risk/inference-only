(in-package "ACL2")

(defun fit14-system-paths-p (paths)
  (if (endp paths)
      t
    (and (consp (car paths))
         (eq (caar paths) :system)
         (stringp (cdar paths))
         (fit14-system-paths-p (cdr paths)))))

(defun fit14-system-tags-p (tags)
  (if (endp tags)
      t
    (and (fit14-system-paths-p (cdar tags))
         (fit14-system-tags-p (cdr tags)))))

(defun fit14-check-loads (xs)
  (if (endp xs)
      t
    (let* ((entry (if (eq (caar xs) 'local) (cadar xs) (car xs)))
           (annotations (cadddr entry)))
      (and (not (cdr (assoc-eq :skipped-proofsp annotations)))
           (not (cdr (assoc-eq :axiomsp annotations)))
           (fit14-system-tags-p (cdr (assoc-eq :ttags annotations)))
           (fit14-check-loads (cdr xs))))))

(defun fit14-print-book-paths (xs channel state)
  (declare (xargs :stobjs state :mode :program))
  (if (endp xs)
      state
    (let* ((entry (if (eq (caar xs) 'local) (cadar xs) (car xs)))
           (path (car entry)))
      (pprogn (if (and (consp path) (eq (car path) :system))
                  (pprogn (princ$ "SYSTEM " channel state)
                          (princ$ (cdr path) channel state))
                (pprogn (princ$ "FILE " channel state)
                        (princ$ path channel state)))
              (newline channel state)
              (fit14-print-book-paths (cdr xs) channel state)))))

(defun fit14-save-book-paths (filename state)
  (declare (xargs :stobjs state :mode :program))
  (mv-let (channel state) (open-output-channel filename :character state)
    (if (not channel)
        (er soft 'fit14-readback "Cannot write load paths.")
      (pprogn (fit14-print-book-paths (global-val 'include-book-alist-all (w state)) channel state)
              (close-output-channel channel state)
              (value :fit14-saved-paths)))))

(defconst *fit14-post-reset-body*
  '(implies (tp-pins-p history)
     (let ((observed (stories260k-board-run-from-reset powerup history)))
       (and (consp observed)
            (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
            (tp-v2-matches history (cdr observed) 1 (stories260k-fixed-rom) (tp-reset))))))

(defconst *fit14-powerup-body*
  '(implies (s14-pu-rows-p rows)
     (let* ((pins (s14-pu-raw-pins rows (s14-pu-before-first-rise fall-first)))
            (records (stories260k-run-from-configured-powerup powerup fall-first rows)))
       (and (equal (s14-pu-pad-before-first-rise fall-first tx-powerup) 1)
            (or (not (consp pins)) (equal (caar pins) 0))
            (tp-v2-matches pins records 0 (stories260k-fixed-rom) (tp-reset))))))

(defmacro fit14-check-world (name body)
  `(assert-event
    (and (equal (getpropc ',name 'untranslated-theorem nil (w state)) ,body)
         (equal (getpropc ',name 'classes :missing (w state)) nil)
         (not (global-val 'skip-proofs-seen (w state)))
         (not (global-val 'redef-seen (w state)))
         (fit14-system-tags-p (global-val 'ttags-seen (w state)))
         (fit14-check-loads (global-val 'include-book-alist-all (w state))))))
