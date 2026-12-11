(in-package "SV")
(include-book "source-pre-head-cache-observer-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-observed-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-bus-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))

(local (defun s03-checked-cache-observer-first-five-match-inputs-p (prefix)
  (let ((bus (s03-cache-plane-bus-output-equations prefix))
        (inputs (s03-cache-plane-input-equations prefix)))
    (and (<= 5 (len bus)) (<= 5 (len inputs))
         (equal (take 5 bus) (take 5 inputs))))))

(local (defun s03-all-cache-observer-first-five-match-inputs-p (prefixes)
  (if (endp prefixes) t
    (and (s03-checked-cache-observer-first-five-match-inputs-p (car prefixes))
         (s03-all-cache-observer-first-five-match-inputs-p (cdr prefixes))))))

(local (defthmd s03-every-configured-cache-observer-shares-the-primitive-input-bus
  (s03-all-cache-observer-first-five-match-inputs-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-cache-observer-first-five-match-inputs-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-listed-cache-plane-has-the-certified-primitive-bus-prefix
  (implies (and (member-equal prefix prefixes) (s03-all-cache-observer-first-five-match-inputs-p prefixes))
    (s03-checked-cache-observer-first-five-match-inputs-p prefix))
  :hints (("Goal"
           :induct (s03-all-cache-observer-first-five-match-inputs-p prefixes)
           :in-theory (union-theories '(s03-all-cache-observer-first-five-match-inputs-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-first-five-observed-cache-words-are-the-first-five-primitive-input-words
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (take 5 (s260-port-values (s03-cache-plane-observed-bus-paths prefix) observed-pre))
             (take 5 (svexlist-eval (s03-cache-plane-input-equations prefix) env)))))
  :hints (("Goal"
           :use (s03-every-configured-cache-observer-shares-the-primitive-input-bus
                 s03-the-cache-plane-observer-reads-the-certified-primitive-bus-words
                 (:instance s03-each-listed-cache-plane-has-the-certified-primitive-bus-prefix
                            (prefixes (s260-cache-planes)))
                 (:instance svexlist-eval-of-take (n 5) (x (s03-cache-plane-input-equations prefix)))
                 (:instance svexlist-eval-of-take (n 5) (x (s03-cache-plane-bus-output-equations prefix))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-checked-cache-observer-first-five-match-inputs-p
                                          (:e equal) (:e natp) (:e nfix))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-taking-the-five-primitive-bus-inputs-discards-the-saved-state-suffix
  (equal (take 5 (append (take 5 words) old)) (take 5 words))
  :hints (("Goal" :in-theory (enable take binary-append len nth)))))

(defthmd s03-the-observed-physical-cache-input-bus-selects-the-core-address-half-and-write-bit
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (bank (if (s03-cache-plane-is-key-p prefix) :kc :vc))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (half (nth 2 prefix))
       (bit (nth 4 prefix))
       (result (s03-head-contact "result" pre)))
    (implies (and (member-equal prefix (s260-cache-planes)) (bitp re) (bitp we)
                  (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
      (equal (take 5 (s260-port-values (s03-cache-plane-observed-bus-paths prefix) observed-pre))
             (list (s03-cache-plane-half-enabled we wa half) (s03-cache-plane-half-enabled re ra half)
                   (4vec-concat 14 wa 0) (4vec-concat 14 ra 0) (4vec-part-select bit 1 result)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-configured-cache-plane-receives-the-measured-core-controls-and-result
                 (:instance s03-the-first-five-observed-cache-words-are-the-first-five-primitive-input-words
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-configured-cache-bus-splits-active-addresses-and-extracts-the-write-data-bit
                            (we (caddr (s03-pre-head-cache-controls
                                  (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (re (car (s03-pre-head-cache-controls
                                  (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (wa (cadddr (s03-pre-head-cache-controls
                                  (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (ra (cadr (s03-pre-head-cache-controls
                                  (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (result (s03-head-contact "result"
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                            (q (cadr (svexlist-eval (s03-cache-plane-saved-equations prefix)
                                       (s03-source-edge-environment prior pins (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-cache-plane-bus-observations
                                          s03-taking-the-five-primitive-bus-inputs-discards-the-saved-state-suffix
                                          car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
