(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix-boundaries"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-working-hold-command-frame-p (frame)
  (b* (((list source edge & sampled) frame))
    (and (natp edge)
         (s03-service-command-state-matches-reference-p source sampled)
         (s03-saved-parser-fields-defined-p source)
         (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator source))
         (<= (len (acl2::tp-get :tape sampled)) 128)
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled)))
         (acl2::s03-reference-settings-deadline-p sampled))))

(local (defthmd s03-the-command-proof-wait-pin-is-the-hold-checkers-timeout-projection
  (equal (nth 9 (s03-measured-paths *s03-packet-inputs* pre)) (s260-pin "wait_clocks" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-hold-frame-source-step-is-the-exact-configured-edge
  (equal (car (s03-sampled-hold-frame-step pin frame))
         (mv-nth 0 (s03-configured-source-edge (car frame) pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                            (pins (list pin))))
           :expand ((s03-sampled-hold-frame-after-pins (list pin) frame)
                    (:free (state) (s03-sampled-hold-frame-after-pins nil state))
                    (s03-service-state-after-pins (list pin) (car frame) (s260-source-configuration))
                    (:free (state) (s03-service-state-after-pins nil state (s260-source-configuration))))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-next-edge-number-is-natural
  (natp (1+ (nfix edge)))))

(local (defthm s03-a-natural-working-edge-does-not-need-normalization
  (implies (natp edge) (equal (nfix edge) edge))))

(local (defthmd s03-the-working-command-frame-has-an-already-normalized-edge-number
  (implies (s03-working-hold-command-frame-p frame)
    (equal (nfix (cadr frame)) (cadr frame)))
  :hints (("Goal" :in-theory (enable s03-working-hold-command-frame-p)))))

(local (make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (source '(car frame))
       (edge '(cadr frame))
       (sampled '(cadddr frame))
       (tx-cursor '(cadddr (cddddr frame)))
       (pre `(mv-nth 1 (s03-configured-source-edge ,source pin ,common)))
       (cursor '(list 1 0 pc age i j k ell pos limit)))
    `(defthmd s03-a-related-working-command-frame-derives-the-actual-hold-header-and-preserves-the-command-relation
       (implies (and (s03-working-hold-command-frame-p frame)
                     (s03-matched-sampled-hold-frame-p frame ,cursor tail marks idle)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (not (acl2::s03-sampled-reference-receives-clear-p ,sampled)))
         (and (s03-sampled-hold-clock-released-with-matched-header-p pin frame)
              (s03-working-hold-command-frame-p (s03-sampled-hold-frame-step pin frame))))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                 (prior ,source) (edge ,edge) (sampled ,sampled) (tx-cursor ,tx-cursor))
                      (:instance s03-the-command-proof-wait-pin-is-the-hold-checkers-timeout-projection (pre ,pre))
                      s03-the-hold-frame-source-step-is-the-exact-configured-edge
                      s03-the-first-four-hold-frame-fields-are-the-paired-observer-step
                      (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::state ,sampled))
                      (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,sampled) (acl2::field :tape)))
                :in-theory (union-theories '(s03-working-hold-command-frame-p s03-matched-sampled-hold-frame-p
                                             s03-sampled-hold-clock-released-with-matched-header-p
                                             car-cons cdr-cons (:e member-equal) (:e equal)
                                             s03-the-next-edge-number-is-natural)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(local (defthmd s03-a-natural-active-age-advances-by-at-most-its-integer-bound
  (implies (and (natp age) (integerp bound) (< age bound))
    (<= (1+ age) bound))))

(local (defthmd s03-one-derived-hold-header-is-enough-to-advance-the-complete-working-frame
  (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                (s03-sampled-hold-clock-released-with-matched-header-p pin frame)
                (natp age) (<= 3 age)
                (< age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (s03-matched-sampled-hold-frame-p (s03-sampled-hold-frame-step pin frame)
                                      (list 1 0 pc (1+ age) i j k ell pos limit) tail marks idle))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-released-hold-prefix-matches-the-sampled-service-and-reaches-its-exact-age
                            (pins (list pin)))
                 (:instance s03-a-natural-active-age-advances-by-at-most-its-integer-bound
                            (bound (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))))
           :expand ((s03-sampled-hold-prefix-released-with-matched-headers-p (list pin) frame)
                    (:free (state) (s03-sampled-hold-prefix-released-with-matched-headers-p nil state))
                    (s03-sampled-hold-frame-after-pins (list pin) frame)
                    (:free (state) (s03-sampled-hold-frame-after-pins nil state)))
           :in-theory (union-theories '(len endp car-cons cdr-cons
                                        acl2::commutativity-of-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-induct-over-working-command-and-hold-frame (pins frame age)
  (if (endp pins) (list frame age)
    (s03-induct-over-working-command-and-hold-frame (cdr pins) (s03-sampled-hold-frame-step (car pins) frame)
                                                  (1+ age)))))

(local (defthmd s03-a-nonempty-derived-hold-prefix-keeps-its-slot-age-budget
  (implies (and (consp pins) (natp age) (<= 3 age) (<= (+ age (len pins)) last-age))
    (and (< age last-age) (natp (1+ age)) (<= 3 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) last-age)))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd stories260k-fit03-released-working-pin-history-derives-each-hold-header-and-keeps-the-saved-command-state
  (b* (((list & edge & sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (s03-matched-sampled-hold-frame-p frame (list 1 0 pc age i j k ell pos limit) tail marks idle)
                  (natp age) (<= 3 age) (<= (+ age (len pins)) last-age)
                  (acl2::tp-pins-p pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-sampled-hold-prefix-released-with-matched-headers-p pins frame)
           (s03-working-hold-command-frame-p (s03-sampled-hold-frame-after-pins pins frame)))))
  :hints (("Goal"
           :induct (s03-induct-over-working-command-and-hold-frame pins frame age)
           :in-theory (union-theories '(s03-sampled-hold-prefix-released-with-matched-headers-p
                                        s03-sampled-hold-frame-after-pins acl2::tp-pins-p
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        (:induction s03-induct-over-working-command-and-hold-frame)
                                        s03-a-natural-working-edge-does-not-need-normalization
                                        s03-the-working-command-frame-has-an-already-normalized-edge-number
                                        len endp car-cons cdr-cons (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-related-working-command-frame-derives-the-actual-hold-header-and-preserves-the-command-relation
                            (pin (car pins)))
                 (:instance s03-one-derived-hold-header-is-enough-to-advance-the-complete-working-frame (pin (car pins)))
                 (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin (car pins)))
                 (:instance s03-a-nonempty-derived-hold-prefix-keeps-its-slot-age-budget
                            (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))))))
