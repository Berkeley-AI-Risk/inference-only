(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-tp-get-after-setting-a-field
  (equal (tp-get key (tp-set field value sampled))
         (if (equal key field) value (tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-recording-the-cdf-selection-keeps-the-prior-tape
  (equal (tp-get :tape (ts-update (list :selected token :prefix prefix :row row) sampled))
         (tp-get :tape sampled))
  :hints (("Goal"
           :in-theory (union-theories '(ts-update s03-tp-get-after-setting-a-field
                                        car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
  (let* ((prefix (tp-get :prefix sampled))
       (mass (tp-get :row-data sampled))
       (target (tp-get :target sampled))
       (selected (tp-get :selected sampled))
       (owner (tp-get :owner sampled))
       (tape (tp-get :tape sampled))
       (rng (tp-get :rng sampled))
       (crosses (ts-cdf-cross-p prefix mass target))
       (token (if crosses 511 selected))
       (next-rng (ts-advance rng))
       (selected-state (ts-update (list :selected token :prefix (+ prefix mass) :row 0) sampled))
       (next-state (ts-update (list :phase nil :partial nil :wait 0
                                    :cached (len tape) :rng next-rng
                                    :tape (append tape (list token))) selected-state)))
    (implies (and (equal (tp-get :phase sampled) :cross)
                  (equal (tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (equal (ts-sample-clock rom sampled)
             (mv (tp-reply #x81 token next-state)
                 (list (list :cdf-cross owner 511 prefix mass target (+ prefix mass) crosses)
                       (list :sample-commit owner rng token next-rng)
                       (list :write owner (list :tape (len tape)) token))
                 (list tape rng token next-rng)))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-sample-clock nfix ifix natp s03-recording-the-cdf-selection-keeps-the-prior-tape
                                        (:e member-equal) binary-append
                                        car-cons cdr-cons (:e binary-+) (:e mod) (:e equal)
                                        (:e integerp) (:e <) (:e cons))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-reference-cdf-clock-before-the-last-row-emits-only-the-crossing
  (let* ((row (tp-get :row sampled))
       (prefix (tp-get :prefix sampled))
       (mass (tp-get :row-data sampled))
       (target (tp-get :target sampled))
       (selected (tp-get :selected sampled))
       (owner (tp-get :owner sampled))
       (crosses (ts-cdf-cross-p prefix mass target))
       (token (if crosses row selected)))
    (implies (and (equal (tp-get :phase sampled) :cross)
                  (natp row) (< row 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (equal (ts-sample-clock rom sampled)
             (mv (tp-set :phase :read-mass
                         (ts-update (list :selected token :prefix (+ prefix mass)
                                          :row (mod (+ 1 row) 512)) sampled))
                 (list (list :cdf-cross owner row prefix mass target (+ prefix mass) crosses))
                 nil))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-sample-clock nfix ifix natp (:e member-equal)
                                        car-cons cdr-cons (:e equal) (:e integerp) (:e cons))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
