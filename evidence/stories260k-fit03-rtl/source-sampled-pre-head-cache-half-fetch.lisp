(in-package "SV")
(include-book "source-pre-head-cache-observer-read-matches"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-read-lane"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-reference-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-address-round-trip"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-canonical-cache-half-is-a-bit
  (bitp (acl2::logbit 14 address))
  :hints (("Goal" :in-theory (enable acl2::logbit bitp)))))

(local (defthmd s03-the-cache-read-address-decodes-to-its-logical-layer-time-and-lane
  (implies (s03-pre-head-cache-logical-key-p key)
    (equal (s260-address-from-pins (car key) (s14-flat-address key)) key))
  :hints (("Goal"
           :use (s03-a-logical-cache-key-reconstructs-from-its-four-coordinates
                 (:instance s03-a-reference-destination-in-the-observer-layout-round-trips-through-the-issue-address
                            (dst key) (path t)))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p
                                        s03-reference-issue-destination-has-observer-shape-p
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-cache-fetch-half-reports-only-its-selected-sampled-reference-read
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (key (list bank ell j (+ (* 8 (logtail 1 i)) k)))
       (value (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil))
       (active (equal pc (if (eq bank :kc) 43 51))))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (natp pc) (< pc 98)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (equal (s260-kv-half-row bank unit half nil observed-pre observed-post)
             (if (and active (equal half (acl2::logbit 14 (s14-flat-address key))))
                 (list (list bank key value)) nil))))
  :hints (("Goal"
           :use ((:instance s03-the-canonical-cache-half-is-a-bit
                            (address (s14-flat-address (list bank ell j (+ (* 8 (logtail 1 i)) k)))))
                 (:instance stories260k-fit03-the-released-pre-head-cache-ports-read-and-write-exactly-the-decoded-sites-and-addresses
                            (common (s260-source-configuration)) (age 0))
                 (:instance s03-an-active-sampled-cache-read-selects-one-initialized-reference-key (age 0))
                 (:instance stories260k-fit03-the-active-sampled-cache-read-word-fits-its-signed-sixteen-bit-issue-lane (age 0))
                 (:instance s03-the-cache-half-observer-reads-the-fitted-read-enable-and-address-vectors
                            (count 16) (pins pin))
                 (:instance s03-the-cache-read-address-decodes-to-its-logical-layer-time-and-lane
                            (key (list bank ell j (+ (* 8 (logtail 1 i)) k))))
                 (:instance s03-a-selected-post-cache-data-vector-reads-the-initialized-reference-word
                            (key (list bank ell j (+ (* 8 (logtail 1 i)) k))) (pins pin)
                            (cursor (list 1 0 pc 0 i j k ell pos limit)) (ram (acl2::tp-get :ram sampled)))
                 (:instance s03-the-split-cache-enable-is-defined-whenever-its-logical-address-is-defined
                            (enable (car (s03-pre-head-cache-controls bank
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (address (cadr (s03-pre-head-cache-controls bank
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))))
                 (:instance s03-an-observed-cache-half-read-decodes-the-full-address-and-signed-word
                            (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
                            (enable (car (s03-pre-head-cache-controls bank
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (address (cadr (s03-pre-head-cache-controls bank
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (word (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k)) (acl2::tp-get :ram sampled) nil nil))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-pre-head-cache-reference-address s03-cache-plane-half-enabled
                                          car-cons cdr-cons member-equal (:e equal) (:e consp) (:e bitp)
                                          (:e natp) (:e <) (:e eql))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
