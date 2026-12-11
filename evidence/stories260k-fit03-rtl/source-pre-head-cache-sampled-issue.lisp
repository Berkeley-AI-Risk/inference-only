(in-package "SV")
(include-book "source-pre-head-cache-reference-operand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-reference-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-issue-recipe"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-working-cursor-pc-port-is-the-measured-pc-contact
  (equal (nth 2 (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre))
         (s03-head-contact "pc" pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact nth)
                           (svex-env-lookup))))))

(local (defthmd s03-the-third-saved-cursor-word-is-the-pc-on-the-next-measured-edge
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment saved pin common))))
    (equal (s03-head-contact "pc" pre)
           (nth 2 (s03-pre-head-saved-cursor saved))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (prior saved) (pins pin))
                 (:instance s03-the-working-cursor-pc-port-is-the-measured-pc-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment saved pin common))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-the-physical-third-issue-argument-is-the-sampled-reference-cache-operand
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (word (acl2::tp-read (car keys) (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (member-equal bank '(:kc :vc))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (equal (nth 2 (s03-measured-paths (s260-operand-outputs) issue))
             (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-cache-fetch-and-wait-deliver-the-old-data-bit-to-the-issue-contact (bit 0))
                 stories260k-fit03-the-cache-issue-port-receives-the-encoded-word-of-the-active-sampled-reference-read
                 (:instance stories260k-fit03-the-active-sampled-cache-read-word-fits-its-signed-sixteen-bit-issue-lane (age 0))
                 (:instance s03-the-third-saved-cursor-word-is-the-pc-on-the-next-measured-edge
                            (saved (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                     wait-pin (s260-source-configuration)))))
                            (pin issue-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-measured-cache-operand-at-issue-encodes-the-signed-cache-word
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                    wait-pin (s260-source-configuration))))
                                  issue-pin (s260-source-configuration)))
                            (word (acl2::tp-read (car (s03-ordinary-reference-read-keys bank
                                                   (cddar (acl2::s03-sampled-decoded-instruction sampled))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                                                (acl2::tp-get :ram sampled) nil nil))))
           :in-theory (union-theories '(s03-cache-issue-word nth car-cons cdr-cons
                                        (:e zp) (:e <) (:e binary-+) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
