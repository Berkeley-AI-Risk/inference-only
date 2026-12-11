(in-package "SV")
(include-book "source-sampled-pre-head-released-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-opening-issue-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-tape-fetch-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-work-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-opening-cursor-orders-the-tape-position-and-limit
  (implies (s14-progress-domain (list 1 0 0 0 0 0 0 0 pos limit))
    (and (unsigned-byte-p 7 pos) (<= pos limit)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 0 0 0 0 0 0 pos limit)))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-aligned-opening-clock-addresses-an-admitted-token
  (b* ((tape (acl2::tp-get :tape sampled))
       (cursor (list 1 0 0 0 0 0 0 0 pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor))
      (and (unsigned-byte-p 7 pos) (natp pos) (< pos (len tape)) (s14-progress-domain cursor))))
  :hints (("Goal"
           :use (s03-an-opening-cursor-orders-the-tape-position-and-limit)
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p nth car-cons cdr-cons
                                        unsigned-byte-p integer-range-p natp (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-an-admitted-token-fits-the-opening-operand
  (implies (and (acl2::m5dp-token-list-p tape) (natp pos) (< pos (len tape)))
    (unsigned-byte-p 9 (nth pos tape)))
  :hints (("Goal" :induct (nth pos tape)
           :in-theory (enable acl2::m5dp-token-list-p nth len)))))

(local (defthmd s03-the-opening-reference-site-transaction-argument-is-its-tape-token
  (implies (and (natp pos) (integerp (nth pos tape)))
    (equal (cadr (car (cadr (acl2::tp-transaction
                            (list (nth 0 *s14-pc-insns*)
                                  (acl2::s03-numbered-site-index-environment 0 0 0 0 pos))
                            ram rom tape))))
           (nth pos tape)))
  :hints (("Goal"
           :in-theory (e/d (acl2::s03-numbered-site-index-environment acl2::tp-transaction
                            acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index
                            acl2::tp-get acl2::tp-read acl2::tp-value)
                           (nth floor mod))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (entry '(list 1 0 0 0 0 0 0 0 pos limit))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (post `(mv-nth 2 (s03-work-edge ,issue-env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,issue-env ,issue ,post)))
       (tape '(acl2::tp-get :tape sampled))
       (argument `(cadr (car (cadr (acl2::s03-sampled-decoded-transaction ,rom sampled)))))
       (token `(nth pos ,tape))
       (typed '((s03-typed-sampler-registers-p (s03-service-sampler-state prior))
                (equal (car (s03-service-sampler-state prior)) 0)))
       (boundary
        `((equal (s03-pre-head-saved-cursor prior) ,entry)
          (s03-sampled-source-cursor-aligned-p prior ,rom sampled greedy tail shadow dirty)
          (consp (acl2::tp-get :plan sampled))
          (acl2::m5dp-token-list-p ,tape) (s03-saved-tape-matches-logical-tape-p ,tape prior)))
       (released
        `((equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" ,wait) 0))))
    `(progn
       (local (defthmd s03-the-two-released-sampled-opening-clocks-deliver-the-tape-token-to-issue
         (implies (and ,@boundary ,@typed ,@released)
           (and (equal (s03-saved-tape-fetch ,waited) ,token)
                (equal (s03-pre-head-saved-cursor ,waited) (list 1 0 0 2 0 0 0 0 pos limit))
                (unsigned-byte-p 9 ,token)))
         :hints (("Goal"
                  :use ((:instance s03-the-aligned-opening-clock-addresses-an-admitted-token (rom ,rom))
                        (:instance s03-an-admitted-token-fits-the-opening-operand (tape ,tape))
                        (:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                                   (pc 0) (lane 0) (common ,common))
                        (:instance stories260k-fit03-the-live-pc-zero-intake-clock-fetches-the-current-position-from-the-physical-tape
                                   (pins fetch-pin) (position pos) (tape ,tape))
                        (:instance stories260k-fit03-the-configured-tape-read-holds-its-saved-token-after-the-entry-fetch
                                   (pins wait-pin) (age 1) (pc 0) (live 1) (position pos) (prior ,fetched))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins fetch-pin) (common ,common) (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins fetch-pin) (common ,common))
                        (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                                   (pins fetch-pin) (common ,common))
                        (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                                   (pins wait-pin) (common ,common) (prior ,fetched))
                        (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (pin fetch-pin) (common ,common) (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0)))
                  :in-theory (set-difference-theories
                               (union-theories '(s03-trained-work-edge car-cons cdr-cons
                                                 (:e bitp) (:e natp) (:e unsigned-byte-p) (:e <)
                                                 (:e equal) (:e binary-+) (:e member-equal))
                                               (theory 'minimal-theory))
                               '(mv-nth))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-opening-issue-observer-reads-the-original-sampled-reference-argument
         (implies (and ,@boundary ,@typed ,@released)
           (equal (s260-pin-word (car (s260-port-values (s260-operand-outputs) ,observed)) 64 t)
                  ,argument))
         :hints (("Goal"
                  :use (s03-the-two-released-sampled-opening-clocks-deliver-the-tape-token-to-issue
                        (:instance s03-the-aligned-opening-clock-addresses-an-admitted-token (rom ,rom))
                        (:instance s03-the-opening-reference-site-transaction-argument-is-its-tape-token
                                   (rom ,rom) (ram (acl2::tp-get :ram sampled)) (tape ,tape))
                        (:instance stories260k-fit03-a-live-sampled-pre-head-instruction-computes-the-numbered-site-transaction
                                   (rom ,rom) (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0))
                        (:instance s03-the-actual-opening-issue-observer-reads-the-full-saved-tape-token
                                   (prior ,waited) (pin issue-pin)))
                  :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
