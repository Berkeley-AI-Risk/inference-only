(in-package "SV")
(include-book "source-head-mac-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-actual-tied-head-three-mux-equations-give-signed-sixty-four-bit-arguments
  (implies (and (unsigned-byte-p 40 dot) (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation))
    (equal (svexlist-eval *s03-expected-logit-arg-words*
                         (pairlis$ '("pc" "logit_q" "weight_q" "n_q") (list 99 dot weight activation)))
           (list (loghead 64 (logext 40 dot)) (loghead 64 (logext 10 weight)) (loghead 64 (logext 16 activation)))))
  :rule-classes nil))

(local (defthmd s03-the-tied-head-mux-input-contact-list-uses-the-three-physical-operand-registers
  (implies (and (s03-released-tied-logit-clock-p pre 2 row col)
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (equal (s03-measured-paths *s03-logit-operand-register-paths* pre)
           (list 99 (nth 0 saved) (nth 1 saved) (nth 2 saved))))
  :hints (("Goal"
           :in-theory (enable s03-released-tied-logit-clock-p s03-released-head-state-p s03-measured-paths nth)))))

(local (defthmd s03-observing-a-sign-extended-tied-head-operand-gives-its-original-signed-value
  (implies (and (posp width) (<= width 64))
    (equal (s260-pin-word (loghead 64 (logext width word)) 64 t) (logext width word)))
  :hints (("Goal"
           :use ((:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 64) (word (logext width word))))
           :in-theory (enable acl2::signed-byte-p-logext bitops::signed-byte-p-incr)
           :do-not-induct t))))

(local (defthmd s03-the-three-measured-argument-contacts-project-each-mux-output
  (implies (equal (s03-measured-paths *s03-logit-arg-paths* pre) (list a b c))
    (and (equal (s03-head-contact "arg0" pre) a)
         (equal (s03-head-contact "arg1" pre) b)
         (equal (s03-head-contact "arg2" pre) c)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp)) (theory 'minimal-theory))))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (saved '(s03-physical-head-mac-registers prior))
       (dot `(nth 0 ,saved)) (weight `(nth 1 ,saved)) (activation `(nth 2 ,saved)))
    `(defthmd stories260k-fit03-the-tied-mac-issue-observes-the-three-signed-words-from-its-saved-operand-registers
       (implies (and (s03-released-tied-logit-clock-p ,pre 2 row col)
                     (unsigned-byte-p 40 ,dot) (unsigned-byte-p 10 ,weight) (unsigned-byte-p 16 ,activation))
         (and (equal (s260-pin-word (s03-head-contact "arg0" ,pre) 64 t) (logext 40 ,dot))
              (equal (s260-pin-word (s03-head-contact "arg1" ,pre) 64 t) (logext 10 ,weight))
              (equal (s260-pin-word (s03-head-contact "arg2" ,pre) 64 t) (logext 16 ,activation))))
       :hints (("Goal"
                :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                      (:instance stories260k-fit03-the-measured-logit-mac-reads-its-saved-dot-coefficient-and-activation (env ,env))
                      (:instance s03-the-tied-head-mux-input-contact-list-uses-the-three-physical-operand-registers
                                 (pre ,pre) (saved ,saved))
                      (:instance s03-the-actual-tied-head-three-mux-equations-give-signed-sixty-four-bit-arguments
                                 (dot ,dot) (weight ,weight) (activation ,activation))
                      (:instance s03-the-three-measured-argument-contacts-project-each-mux-output
                                 (pre ,pre) (a (loghead 64 (logext 40 ,dot)))
                                 (b (loghead 64 (logext 10 ,weight))) (c (loghead 64 (logext 16 ,activation)))))
                :in-theory (union-theories '(s03-observing-a-sign-extended-tied-head-operand-gives-its-original-signed-value
                                             cons-equal car-cons cdr-cons (:e pairlis$) (:e posp) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
