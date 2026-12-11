(in-package "SV")
(include-book "source-sampled-pre-head-opening-retirement-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-copy-intake-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-embedding-intake-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-opening-issue-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-embedding-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-single-final-reference-argument-is-the-last-argument
  (equal (last (append args (list argument))) (list argument))
  :hints (("Goal" :induct (last args) :in-theory (enable binary-append last)))))

(local (defthmd s03-the-opening-transaction-returns-its-token-or-embedding-coefficient
  (b* ((transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (op (car transaction))
       (args (cadr transaction)))
    (implies (member-equal op '(:copy :embed))
      (equal (cadddr transaction)
             (if (equal op :copy) (cadar args) (cadar (last args))))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        acl2::tp-value s03-a-single-final-reference-argument-is-the-last-argument
                                        member-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited (car work) ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (post `(mv-nth 2 (s03-work-edge ,issue-env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,issue-env ,issue ,post)))
       (held `(s03-service-state-after-pins work ,waited ,common))
       (retirement `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,held retire-pin ,common))))
       (entry '(list 1 0 pc 0 lane 0 0 0 pos limit))
       (at-issue '(list 1 0 pc 2 lane 0 0 0 pos limit))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (word `(if (equal pc 0)
                  (s260-pin-word (car (s260-port-values (s260-operand-outputs) ,observed)) 64 t)
                (s260-pin-word (s260-core-pin "weight_q" ,observed) 10 t)))
       (defined `(if (equal pc 0)
                     (unsigned-byte-p 9 (s03-saved-tape-fetch ,waited))
                   (unsigned-byte-p 10 (s03-head-contact "weight_q" ,issue))))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (unsigned-byte-p 1 pc) (implies (equal pc 0) (equal lane 0))
          (natp pos) (consp (acl2::tp-get :plan sampled))
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior)
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)
          (equal (car fetch-pin) 1) (bitp (cadr fetch-pin)) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin)) (equal (s03-head-contact "cancel" ,wait) 0))))
    `(progn
       (local (defthmd s03-the-physical-opening-intake-supplies-the-defined-reference-result-operand
         (implies (and ,@boundary)
           (and ,defined (equal ,word (cadddr ,tx))
                (equal (s03-pre-head-saved-cursor ,waited) ,at-issue)
                (s14-progress-domain ,at-issue)))
         :hints (("Goal"
                  :cases ((equal pc 0) (equal pc 1))
                  :use (stories260k-fit03-the-released-copy-intake-installs-the-exact-nine-bit-tape-token
                        (:instance stories260k-fit03-the-released-embedding-intake-installs-the-exact-ten-bit-trained-word
                                   (issue-pin (car work)))
                        (:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                                   (common ,common))
                        (:instance stories260k-fit03-the-opening-issue-observer-reads-the-original-sampled-reference-argument
                                   (issue-pin (car work)))
                        (:instance s03-the-observed-embedding-coefficient-is-the-final-sampled-reference-issue-word
                                   (issue-pin (car work)))
                        (:instance s03-the-opening-transaction-returns-its-token-or-embedding-coefficient (rom ,rom))
                        (:instance stories260k-fit03-a-live-sampled-pre-head-instruction-computes-the-numbered-site-transaction
                                   (rom ,rom) (age 0) (i lane) (j 0) (k 0) (ell 0)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::tp-transaction
                                               unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)
                                               (:e nth) (:e member-equal) car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-opening-source-slot-retires-its-exact-sampled-reference-result
         (implies (and ,@boundary (consp work) (equal (len work) 5)
                       (s03-released-uncancelled-core-pin-prefix-p work ,waited ,common)
                       (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" ,retirement) 0))
           (and (equal (s03-head-contact "store" ,retirement) 1)
                (equal (s03-head-contact "result" ,retirement) (loghead 64 (cadddr ,tx)))))
         :hints (("Goal"
                  :use (s03-the-physical-opening-intake-supplies-the-defined-reference-result-operand
                        (:instance stories260k-fit03-a-released-opening-slot-retires-the-value-measured-at-its-issue
                                   (prior ,waited)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
