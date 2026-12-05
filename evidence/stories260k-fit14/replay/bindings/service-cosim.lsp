; Runnable after a strict include of the fitted native-machine book.
(in-package "SV")

(defun fit14-cosim-observed-bits (names values)
  (if (endp names)
      nil
    (cons (let ((value (cdr (assoc-equal (car names) values))))
            (cond ((eql value 0) #\0) ((eql value 1) #\1) (t #\x)))
          (fit14-cosim-observed-bits (cdr names) values))))

(defun fit14-cosim-steps (pins machine pre-names post-names channel state)
  (declare (xargs :mode :program :stobjs state))
  (if (endp pins)
      state
    (b* (((mv next pre post) (s14-native-observed-rise machine (car pins)))
         (row (append (fit14-cosim-observed-bits pre-names pre)
                      (fit14-cosim-observed-bits post-names post)))
         (state (princ$ (coerce row 'string) channel state))
         (state (newline channel state))
         ; The memo table keys include the evaluation environment. Keeping
         ; past environments would accumulate entries across the whole trace.
         (- (clear-memoize-table 'svex-eval)))
      (fit14-cosim-steps (cdr pins) next pre-names post-names channel state))))

(defun fit14-cosim-write (pins pre-names post-names path state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv channel state) (open-output-channel path :character state))
       ((unless channel) (er soft 'fit14-cosim-write "Unable to open ~x0." path))
       (state (fit14-cosim-steps pins (s14-native-cold nil) pre-names post-names channel state))
       (state (close-output-channel channel state)))
    (value :fit14-acl2-trace-complete)))

(in-package "ACL2")
