(in-package "SV")
(include-book "source-pre-head-cache-read-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-saved-half-read-word (bank half saved)
  (4vec-concat 16
    (s03-cache-read-reassemble-word
      (svexlist-eval (s03-cache-read-half-q-equations bank half 0 16) saved))
    0))

(local (defthmd s03-the-four-read-word-projections-use-only-the-saved-cache-register-delays
  (let* ((exprs (s03-cache-read-half-q-equations bank half 0 16))
         (vars (svexlist-vars exprs)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half))
      (and (equal (svarlist-fix vars) vars)
           (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
           (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*))))))
  :hints (("Goal"
           :cases ((eq bank :kc) (equal half 0))
           :in-theory (union-theories '(member-equal bitp (:e equal)
                                        (:e s03-cache-read-half-q-equations) (:e svexlist-vars)
                                        (:e svarlist-fix) (:e svex-alist-keys)
                                        (:e subsetp-equal) (:e intersectp-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-cache-read-vector-observes-the-persisted-words-even-with-new-service-pins
  (implies (and (member-equal bank '(:kc :vc)) (bitp half))
    (equal (svexlist-eval (s03-cache-read-half-q-equations bank half 0 16)
                         (s03-source-edge-environment prior pins common))
           (svexlist-eval (s03-cache-read-half-q-equations bank half 0 16) prior)))
  :hints (("Goal"
           :use (s03-the-four-read-word-projections-use-only-the-saved-cache-register-delays
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (s03-cache-read-half-q-equations bank half 0 16))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthm stories260k-fit03-the-cache-read-word-observes-only-the-selected-saved-bank-registers
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (half (s03-cache-selector-saved bank prior)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half))
      (equal (s03-measured-paths (list (s03-cache-read-data-path bank)) pre)
             (list (s03-cache-saved-half-read-word bank half prior)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-configured-cache-read-output-is-the-half-selected-by-saved-state
                 (:instance s03-the-cache-read-vector-observes-the-persisted-words-even-with-new-service-pins
                            (half (s03-cache-selector-saved bank prior))))
           :in-theory (union-theories '(s03-cache-saved-half-read-word) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
