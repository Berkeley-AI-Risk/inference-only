(in-package "SV")
(include-book "source-sampled-head-observer-overlay"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-access-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-observer-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-issued-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defconst *s03-mac-base-observer-controls*
  '(("core" . "pc") ("core" . "op") ("core" . "multiply")
    ("core" . "use_w10") ("core" . "issue") ("core" . "logit_re")
    ("core" . "logit_ra") ("core" . "logit_we") ("core" . "logit_wa")
    ("core" . "n_re") ("core" . "n_ra") ("core" . "weight_read")
    ("core" . "weight_addr") ("core" . "arg0") ("core" . "arg1")
    ("core" . "arg2") ("core" . "result")
    ("tape_ram" . "CEA"))))

(local (defconst *s03-mac-base-observer-outputs*
  '(("core" . "logit_q") ("core" . "n_q") ("core" . "weight_q"))))

(local (defthmd s03-the-extended-mac-observer-does-not-shadow-access-gates-or-selected-controls
  (and (not (intersectp-equal (s03-output-keys *s03-head-mac-unrelated-access-paths*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
       (not (intersectp-equal (s03-output-keys *s03-mac-base-observer-controls*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
       (not (intersectp-equal (s03-output-keys *s03-mac-base-observer-outputs*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*))))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-mac-overlay-keeps-all-disabled-access-gates
  (implies (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths* pre)
    (s03-all-observed-pins-zero-p *s03-head-mac-unrelated-access-paths*
                                 (mv-nth 0 (s03-core-effect-probe-pair env pre post))))
  :hints (("Goal"
           :use (s03-the-extended-mac-observer-does-not-shadow-access-gates-or-selected-controls
                 (:instance s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
                            (paths *s03-head-mac-unrelated-access-paths*))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-mac-unrelated-access-paths*) (sample pre))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-mac-unrelated-access-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env pre post)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-mac-overlay-carries-the-selected-ports-and-the-sampled-bank-results
  (let ((observed-pre (mv-nth 0 (s03-core-effect-probe-pair env pre post)))
        (observed-post (mv-nth 1 (s03-core-effect-probe-pair env pre post))))
    (and (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre))
         (equal (s260-core-pin "op" observed-pre) (s03-head-contact "op" pre))
         (equal (s260-core-pin "multiply" observed-pre) (s03-head-contact "multiply" pre))
         (equal (s260-core-pin "use_w10" observed-pre) (s03-head-contact "use_w10" pre))
         (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre))
         (equal (s260-core-pin "logit_re" observed-pre) (s03-head-contact "logit_re" pre))
         (equal (s260-core-pin "logit_ra" observed-pre) (s03-head-contact "logit_ra" pre))
         (equal (s260-core-pin "logit_we" observed-pre) (s03-head-contact "logit_we" pre))
         (equal (s260-core-pin "logit_wa" observed-pre) (s03-head-contact "logit_wa" pre))
         (equal (s260-core-pin "n_re" observed-pre) (s03-head-contact "n_re" pre))
         (equal (s260-core-pin "n_ra" observed-pre) (s03-head-contact "n_ra" pre))
         (equal (s260-core-pin "weight_read" observed-pre) (s03-head-contact "weight_read" pre))
         (equal (s260-core-pin "weight_addr" observed-pre) (s03-head-contact "weight_addr" pre))
         (equal (s260-core-pin "arg0" observed-pre) (s03-head-contact "arg0" pre))
         (equal (s260-core-pin "arg1" observed-pre) (s03-head-contact "arg1" pre))
         (equal (s260-core-pin "arg2" observed-pre) (s03-head-contact "arg2" pre))
         (equal (s260-core-pin "result" observed-pre) (s03-head-contact "result" pre))
         (equal (s260-core-pin "logit_q" observed-post) (s03-head-contact "logit_q" post))
         (equal (s260-core-pin "n_q" observed-post) (s03-head-contact "n_q" post))
         (equal (s260-core-pin "weight_q" observed-post) (s03-head-contact "weight_q" post))
         (equal (s260-pin '("tape_ram" . "CEA") observed-pre) (s260-pin '("tape_ram" . "CEA") pre))))
  :hints (("Goal"
           :use (s03-the-extended-mac-observer-does-not-shadow-access-gates-or-selected-controls
                 (:instance s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
                            (paths *s03-mac-base-observer-controls*))
                 (:instance s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
                            (paths *s03-mac-base-observer-outputs*)))
           :in-theory (union-theories '(s03-measured-paths s260-core-pin s260-pin s03-head-contact
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-tied-mac-issues-only-on-its-measured-trained-lane
  (implies (and (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))
                (equal (s260-core-pin "multiply" pre) 1)
                (equal (s260-core-pin "use_w10" pre) 1)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s260-issued-computation pre post) (if (equal age 2) '(:trained) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch (:e eql) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-observed-tied-head-weight-rail-retains-the-reference-signed-coefficient
  (implies (signed-byte-p 10 weight)
    (equal (s260-pin-word (loghead 10 weight) 10 t) weight))
  :hints (("Goal"
           :use ((:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 10) (word weight)))
           :in-theory (union-theories '((:e posp)) (theory 'minimal-theory))))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (overlay `(s03-core-effect-probe-pair ,env ,pre ,post))
       (seen-pre `(mv-nth 0 ,overlay))
       (seen-post `(mv-nth 1 ,overlay))
       (rom '(acl2::stories260k-fixed-rom))
       (key '(list :rom :emb 0 row col))
       (fetched-dot '(s260-pin-word (s03-physical-logit-row row prior) 40 t))
       (fetched-activation '(s260-pin-word (s03-physical-final-normalization-word col prior) 16 t))
       (fetched-weight `(acl2::tp-read ,key nil ,rom nil))
       (regs '(s03-physical-head-mac-registers prior))
       (arg0 `(logext 40 (nth 0 ,regs)))
       (arg1 `(logext 10 (nth 1 ,regs)))
       (arg2 `(logext 16 (nth 2 ,regs)))
       (result `(s260-pin-word (s03-head-contact "result" ,pre) 40 t))
       (dot `(if (equal age 0) ,fetched-dot ,arg0))
       (weight `(if (equal age 0) ,fetched-weight ,arg1))
       (activation `(if (equal age 0) ,fetched-activation ,arg2))
       (ordered `(s03-head-mac-read-rows row col ,dot ,weight ,activation))
       (dest '(list :logit row))
       (fetch `(if (equal age 0) ,ordered nil))
       (retire `(if (equal age 7) (list (list :logit ,dest ,result)) nil))
       (base `((s03-released-tied-logit-clock-p ,pre age row col)
               (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0))))
    `(progn
       (local (defthmd s03-the-configured-mac-observation-uses-the-scheduled-physical-banks-and-reference-rom
         (implies (and ,@base)
           (and (equal (s260-source-access-rows nil ,seen-pre ,seen-post)
                       (if (equal age 0) (list (caddr ,ordered) (car ,ordered) (cadr ,ordered)) nil))
                (equal (s260-source-access-rows t ,seen-pre ,seen-post) ,retire)
                (equal (s260-tape-row t ,seen-pre ,seen-post) nil)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-each-released-tied-mac-clock-exposes-the-exact-three-fetch-gates-and-coordinates
                                   (env ,env))
                        (:instance stories260k-fit03-the-tied-mac-fetch-uses-the-saved-dot-and-activation-and-the-fixed-reference-coefficient
                                   (ram nil) (tape nil))
                        (:instance s03-the-tied-head-weight-address-decodes-to-the-exact-embedding-coordinate)
                        (:instance s03-the-mac-overlay-keeps-all-disabled-access-gates (env ,env) (pre ,pre) (post ,post))
                        (:instance s03-the-mac-overlay-carries-the-selected-ports-and-the-sampled-bank-results
                                   (env ,env) (pre ,pre) (post ,post))
                        (:instance s03-the-tied-mac-observer-accesses-exactly-the-three-selected-fetch-rows-and-the-retiring-logit-row
                                   (pre ,seen-pre) (post ,seen-post))
                        (:instance s03-the-observed-tied-head-weight-rail-retains-the-reference-signed-coefficient
                                   (weight ,fetched-weight)))
                  :in-theory (union-theories '(s03-head-mac-read-rows s03-released-tied-logit-clock-p
                                               unsigned-byte-p integer-range-p natp car-cons cdr-cons
                                               (:e bitp) (:e equal) (:e binary-+) (:e binary-*))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-configured-tied-mac-clock-observes-the-three-fetches-trained-issue-or-logit-retirement-in-order
         (implies (and ,@base (equal (car pins) 1) (equal (s03-core-saved-fault prior) 0)
                       (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                       (implies (equal age 2)
                         (and (unsigned-byte-p 40 (nth 0 ,regs)) (unsigned-byte-p 10 (nth 1 ,regs))
                              (unsigned-byte-p 16 (nth 2 ,regs)) (equal earlier-reads ,ordered))))
           (equal (s03-observed-core-edge prior pins owner earlier-reads)
                  (mv (mv-nth 0 (s03-work-edge ,env))
                      (cond ((equal age 0) (s260-effect-rows :read owner ,ordered))
                            ((equal age 2) (list (list :issue owner :mac
                                                      (list (list ,dest ,arg0) (list ,key ,arg1)
                                                            (list (list :n col) ,arg2)) ,dest)))
                            ((equal age 7) (list (list :write owner ,dest ,result)))
                            (t nil))
                      ,fetch nil)))
         :hints (("Goal"
                  :use (s03-the-configured-mac-observation-uses-the-scheduled-physical-banks-and-reference-rom
                        (:instance stories260k-fit03-each-released-tied-mac-clock-exposes-the-exact-three-fetch-gates-and-coordinates
                                   (env ,env))
                        (:instance s03-the-released-head-observer-measures-both-iterative-engines-idle-before-and-after-the-clock
                                   (common ,common))
                        (:instance s03-the-mac-overlay-carries-the-selected-ports-and-the-sampled-bank-results
                                   (env ,env) (pre ,pre) (post ,post))
                        (:instance s03-the-tied-mac-issues-only-on-its-measured-trained-lane (pre ,seen-pre) (post ,seen-post))
                        (:instance stories260k-fit03-the-tied-mac-issue-observes-the-three-signed-words-from-its-saved-operand-registers
                                   (common ,common))
                        (:instance s03-the-core-observer-of-a-tied-mac-orders-the-reads-and-uses-their-addresses-for-its-issue
                                   (pre ,seen-pre) (post ,seen-post) (column col)
                                   (dot ,dot) (weight ,weight) (activation ,activation) (result ,result)))
                  :in-theory (union-theories '(s03-observed-core-edge s03-released-tied-logit-clock-p
                                               s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p
                                               unsigned-byte-p integer-range-p natp (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
