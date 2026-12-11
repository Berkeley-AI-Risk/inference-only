(in-package "SV")
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-numbered-cache-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthmd s03-the-observed-third-pre-head-dot-product-word-is-its-sampled-reference-cache-word
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (env (s03-source-edge-environment waited issue-pin common))
       ((mv & issue post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env issue post))
       (pc (if (eq bank :kc) 43 51))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (value (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (member-equal bank '(:kc :vc))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry) (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (equal (s260-pin-word (nth 2 (s260-port-values (s260-operand-outputs) observed-pre)) 64 t)
             value)))
  :hints (("Goal"
           :use (stories260k-fit03-the-numbered-key-or-value-cache-operand-fits-the-lane-and-matches-the-physical-issue-slot
                 (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                            (env (s03-source-edge-environment
                                 (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     prior fetch-pin (s260-source-configuration))))
                                   wait-pin (s260-source-configuration))))
                                 issue-pin (s260-source-configuration))))
                 (:instance bitops::signed-byte-p-incr
                            (bitops::a 16) (bitops::b 64)
                            (bitops::x (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 64) (word (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))))
           :in-theory (set-difference-theories
                        (union-theories '((:e posp) (:e equal) (:e <)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
