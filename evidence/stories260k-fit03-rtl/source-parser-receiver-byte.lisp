(in-package "SV")
(include-book "source-receiver-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-only-receiver-delays-feed-the-saved-receiver-projection
  (let ((vars (svexlist-vars *s03-rx-saved-state-expressions*)))
    (and (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svexlist-vars) (:e svarlist-fix) (:e svex-alist-keys)
                                        (:e subsetp-equal) (:e intersectp-equal) (:e cons))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-repeated-reset-binding-keeps-the-saved-receiver-projection
  (equal (s03-receiver-state (acons "rst_n" value env)) (s03-receiver-state env))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-rx-saved-state-expressions*) (env1 (acons "rst_n" value env)) (env2 env)))
           :in-theory (e/d (s03-receiver-state svex-envs-agree svex-env-lookup-of-cons-split
                            (:e svexlist-vars) acons)
                           (svex-env-lookup svexlist-eval))))))

(local (defthmd s03-released-packet-receiver-inputs-come-from-the-saved-receiver-vector
  (implies (equal (car pins) 1)
    (equal (s03-measured-paths *s03-rx-contact-paths* (mv-nth 1 (s03-configured-source-edge prior pins common)))
           (s03-receiver-state prior)))
  :hints (("Goal"
           :use (s03-only-receiver-delays-feed-the-saved-receiver-projection
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-rx-saved-state-expressions*))
                 (:instance s03-released-source-rx-before-rise-is-the-delay-state
                            (env (cdr (s03-source-edge-environment prior pins common))))
                 (:instance s03-a-repeated-reset-binding-keeps-the-saved-receiver-projection
                            (value 1) (env (cdr (s03-source-edge-environment prior pins common))))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes
                            (paths *s03-rx-contact-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-receiver-state s03-configured-source-edge s03-source-edge-environment
                                        (:e s03-known-measured-paths-p) acons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-receiver-vector-includes-the-parser-byte-and-valid-contacts
  (implies (equal (s03-measured-paths *s03-rx-contact-paths* pre) saved)
    (equal (s03-measured-paths '("rx_valid" "rx_byte") pre) (list (nth 6 saved) (nth 7 saved))))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth)))))

(local (defthmd s03-the-reference-receiver-byte-is-the-valid-saved-eight-bit-word
  (implies (s14-rxp saved)
    (and (bitp (nth 6 saved)) (unsigned-byte-p 8 (nth 7 saved))
         (equal (nth 6 (s14-rx-decode saved)) (if (equal (nth 6 saved) 1) (nth 7 saved) nil))))
  :hints (("Goal" :in-theory (enable s14-rxp s14-rx-widths s14-rx-decode nth)))))

(defthm stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       ((list valid byte) (s03-measured-paths '("rx_valid" "rx_byte") pre))
       (saved (s03-receiver-state prior)))
    (implies (and (equal (car pins) 1) (s14-rxp saved))
      (and (bitp valid) (unsigned-byte-p 8 byte)
           (equal (nth 6 (s14-rx-decode saved)) (if (equal valid 1) byte nil)))))
  :hints (("Goal"
           :use (s03-released-packet-receiver-inputs-come-from-the-saved-receiver-vector
                 (:instance s03-a-measured-receiver-vector-includes-the-parser-byte-and-valid-contacts
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (saved (s03-receiver-state prior)))
                 (:instance s03-the-reference-receiver-byte-is-the-valid-saved-eight-bit-word
                            (saved (s03-receiver-state prior))))
           :in-theory (union-theories '(car-cons cdr-cons cons-equal) (theory 'minimal-theory))))
  :rule-classes nil)
