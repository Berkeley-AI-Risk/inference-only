(in-package "SV")
(include-book "native-known-controls-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-tape-counter-expected (which)
  (let* ((old-length (s14-public-control-word '("length" "length" 8) :old))
         (old-cache (s14-public-control-word '("cached" "cached" 7) :old))
         (permit (s14-public-limit-term 1 (s14-public-pre-contact "chip/service/n216_7")))
         (selected (if (eq which :length)
                       (svex-call '?
                         (list (s14-public-limit-term 1 (s14-public-pre-contact "chip/service/n135_3"))
                               (svex-call '+ (list old-length 1))
                               old-length))
                     (svex-call '?
                       (list (s14-public-limit-term 1 (s14-public-pre-contact "chip/service/done_Z"))
                             old-length old-cache)))))
    (s14-public-limit-term (if (eq which :length) 8 7)
      (svex-call '? (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
                         (svex-call '? (list permit selected 0))
                         0)))))

(defund s14-tape-counter-risen (which)
  (s14-public-control-word
    (if (eq which :length) '("length" "length" 8) '("cached" "cached" 7))
    :high))

(defun s14-tape-counter-clock-proof-event (which theorem)
  (declare (xargs :mode :program))
  (b* ((actual (s14-tape-counter-risen which))
       (expected (s14-tape-counter-expected which))
       (proof (s14-public-proof-for-difference
                (s14-public-bit-difference actual expected) *s14-fitted-completion-inputs*)))
    `(defthmd ,theorem
       (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
         (equal (svex-eval (s14-tape-counter-risen ,which) env)
                (svex-eval (s14-tape-counter-expected ,which) env)))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-tape-counter-risen ,which))
                  (rhs (s14-tape-counter-expected ,which))
                  (masks *s14-fitted-completion-inputs*) (proof ',proof)))
         :in-theory (union-theories '((:e s14-tape-counter-expected) (:e s14-tape-counter-risen)
                     (:e s14-public-bit-difference) (:e svar-boolmasks-p)
                     (:e s14-snapshot-verified-proof))
                    (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-tape-counter-clock-proof-event
  :length 's14-actual-tape-length-equation-follows-the-physical-write-and-clear)))
(make-event (value (s14-tape-counter-clock-proof-event
  :cached 's14-actual-raw-cache-equation-follows-the-physical-done-and-clear)))
