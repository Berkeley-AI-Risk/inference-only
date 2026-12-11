(in-package "SV")
(include-book "source-sampled-pre-head-scan-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-short-slot-transmit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-interruption-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))

(defund s03-finish-short-arithmetic-history (pins frame marks target)
  (b* (((mv used rest final &) (s03-scan-complete-released-pre-head-slots pins frame marks target))
       (rom (acl2::stories260k-fixed-rom))
       ((mv partial suffix) (acl2::s03-split-released-slot-pins (s03-saved-pre-head-slot-length (car final))
                              rest (cadr final) rom (cadddr final))))
    (if (consp suffix)
        (b* ((pin (car suffix)) (after (s03-sampled-hold-frame-after-pins partial final)))
          (mv (append used (append partial (list pin))) (cdr suffix) (s03-sampled-interruption-cursor after pin)))
      (mv (append used partial) nil nil))))

(local (defthmd s03-a-binary-reset-contact-is-either-zero-or-one
  (implies (acl2::tp-pins-p (list pin))
    (or (equal (car pin) 0) (equal (car pin) 1)))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p bitp) :do-not-induct t))))

(local (defthmd s03-a-binary-history-is-a-true-list
  (implies (acl2::tp-pins-p pins) (true-listp pins))
  :hints (("Goal" :induct (acl2::tp-pins-p pins) :in-theory (enable acl2::tp-pins-p true-listp)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (scan '(s03-scan-complete-released-pre-head-slots pins frame marks target))
       (used `(mv-nth 0 ,scan)) (rest `(mv-nth 1 ,scan))
       (last `(mv-nth 2 ,scan)) (last-marks `(mv-nth 3 ,scan))
       (count `(s03-saved-pre-head-slot-length (car ,last)))
       (split `(acl2::s03-split-released-slot-pins ,count ,rest (cadr ,last) ,rom (cadddr ,last)))
       (partial `(mv-nth 0 ,split)) (suffix `(mv-nth 1 ,split)) (pin `(car ,suffix))
       (prefix `(append ,used ,partial))
       (terminal `(s03-sampled-hold-frame-after-pins ,partial ,last))
       (at-stop `(s03-source-and-reference-state-after-clocks ,prefix ,prior ,edge ,ghost ,rom ,ref))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks) (acl2::tp-pins-p pins)
               (natp ,edge) (<= target 98) (< (caddr (s03-pre-head-saved-cursor (car ,last))) target))))
    `(progn
       (local (defthmd s03-the-short-arithmetic-tail-ends-at-the-real-cancelled-or-exhausted-prefix
         (implies (and ,@base)
           (and (true-listp ,prefix) (equal (append ,prefix ,suffix) pins) (acl2::tp-pins-p ,suffix)
                (equal (car ,terminal) (car ,at-stop)) (equal (cadr ,terminal) (cadr ,at-stop))
                (equal (caddr ,terminal) (caddr ,at-stop)) (equal (cadddr ,terminal) (cadddr ,at-stop))
                (not (acl2::tp-get :tx (cadddr ,terminal)))
                (implies (consp ,suffix)
                  (or (equal (car ,pin) 0)
                      (and (equal (car ,pin) 1) (acl2::s03-sampled-reference-receives-clear-p (cadddr ,terminal)))))))
         :hints (("Goal"
                  :use (s03-a-complete-slot-scan-stopping-before-its-target-leaves-a-short-released-prefix
                        s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                        stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix ,used) (suffix ,partial))
                        (:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix (pins ,prefix))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (pins ,partial) (frame ,last))
                        (:instance s03-a-released-short-arithmetic-slot-ends-with-the-reference-transmitter-idle
                                   (pins ,partial) (frame ,last) (marks ,last-marks))
                        (:instance s03-a-binary-history-is-a-true-list (pins ,used))
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins ,suffix))
                        (:instance s03-a-binary-reset-contact-is-either-zero-or-one (pin ,pin)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-related-pre-head-slot-entry-p
                                               s03-working-hold-command-frame-p acl2::associativity-of-append
                                               acl2::true-listp-of-append car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-short-arithmetic-history-exhausts-its-pins-or-resumes-after-the-actual-interruption
         (implies (and ,@base)
           (b* (((mv through next cursor) (s03-finish-short-arithmetic-history pins frame marks target)))
             (s03-sampled-service-prefix-p pins through next ,prior ,edge ,ghost ,ref cursor ,rom)))
         :hints (("Goal"
                  :use (stories260k-fit03-an-arithmetic-scan-stopping-below-its-target-matches-through-exhaustion-or-interruption
                        s03-the-short-arithmetic-tail-ends-at-the-real-cancelled-or-exhausted-prefix
                        (:instance s03-the-interrupting-reset-or-clear-returns-control-at-the-next-physical-pin
                                   (prefix ,prefix) (suffix ,suffix) (frame ,terminal) (prior ,prior)
                                   (start ,edge) (ghost ,ghost) (sampled ,ref)))
                  :in-theory (union-theories '(s03-finish-short-arithmetic-history s03-sampled-service-prefix-p
                                               acl2::associativity-of-append acl2::append-of-nil acl2::list-fix-when-true-listp
                                               acl2::tp-pins-p mv-nth car-cons cdr-cons (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
