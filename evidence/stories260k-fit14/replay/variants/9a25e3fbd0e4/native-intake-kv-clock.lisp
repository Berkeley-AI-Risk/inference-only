; The real fit14 K/V read and hold clocks with a specified RAM word.
(in-package "SV")

(include-book "native-intake-kv-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-cycles" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-intake-kv-pc (v)
  (if v 51 43))

(defun s14-intake-kv-role (v)
  (if v :vc :kc))

(defund s14-intake-kv-clock-p (v prior rx0 rx1 rx2)
  (b* ((view (m5d-vg-cursor-view prior))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
       (middle (s14-public-native-high prior 1 rx0))
       (bank (m5d-rkv-bank ell)))
    (and (booleanp v)
         (s14-intake-prefix-p prior rx0 rx1 rx2 (s14-intake-kv-pc v) i j k ell pos limit)
         (m5d-rkv-read-typing v bank prior rx0)
         (m5d-rkv-read-typing v bank middle rx1))))

(defthmd s14-intake-kv-clock-p-supplies-both-fitted-read-clocks
   (b* ((initial (list 1 0 (s14-intake-kv-pc v) 0 i j k ell pos limit))
        (middle (s14-public-native-high prior 1 rx0))
        (bank (m5d-rkv-bank ell)))
     (implies (and (equal (m5d-vg-cursor-view prior) initial)
                   (s14-intake-kv-clock-p v prior rx0 rx1 rx2))
       (and (bitp bank) (bitp rx0) (bitp rx1)
            (m5d-rkv-healthy-clock prior rx0)
            (m5d-rkv-healthy-clock middle rx1)
            (m5d-rkv-reached prior rx0 initial)
            (m5d-rkv-reached middle rx1 (list 1 0 (s14-intake-kv-pc v) 1 i j k ell pos limit))
            (m5d-rkv-read-typing v bank prior rx0)
            (m5d-rkv-read-typing v bank middle rx1))))
   :hints (("Goal"
            :use ((:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
                             (pc (s14-intake-kv-pc v)))
                  (:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
                             (pc (s14-intake-kv-pc v)) (age 0) (rx rx0)))
            :in-theory (union-theories '(s14-intake-kv-clock-p s14-intake-prefix-p
                                         s14-reached-arithmetic-interval-p
                                         s14-intake-age-two-state
                                         m5d-rkv-reached m5d-rkv-healthy-clock
                                         m5d-rkv-bank (:e bitp) (:e equal) (:e nth)
                                         nth endp (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
            :do-not-induct t)))

(defthmd s14-intake-kv-clock-p-captures-ram-word-and-selector-through-age-one
  (b* ((view (m5d-vg-cursor-view prior))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view))
       (bank (m5d-rkv-bank ell))
       (middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1)))
    (implies (s14-intake-kv-clock-p v prior rx0 rx1 rx2)
      (and (equal (m5d-rkv-selector v middle) bank)
           (equal (m5d-rkv-selector v issue) bank)
           (equal (m5d-rkv-register-word v bank 16 middle) (m5d-rkv-ram-word v bank 16 (m5d-rkv-row ell i j k) prior))
           (equal (m5d-rkv-register-word v bank 16 issue) (m5d-rkv-ram-word v bank 16 (m5d-rkv-row ell i j k) prior)))))
  :hints (("Goal"
           :use ((:instance s14-intake-kv-clock-p-supplies-both-fitted-read-clocks
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
                 (:instance m5d-real-kv-selector-captures-the-fetch-depth-and-holds-otherwise
                            (pc (s14-intake-kv-pc v)) (age 0) (rx rx0)
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
                 (:instance m5d-real-kv-selector-captures-the-fetch-depth-and-holds-otherwise
                            (pc (s14-intake-kv-pc v)) (age 1) (rx rx1) (prior (s14-public-native-high prior 1 rx0))
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
                 (:instance m5d-routed-kv-fetch-captures-its-entire-word-or-frames
                            (pc (s14-intake-kv-pc v)) (age 0) (rx rx0)
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
                 (:instance m5d-routed-kv-fetch-captures-its-entire-word-or-frames
                            (pc (s14-intake-kv-pc v)) (age 1) (rx rx1) (prior (s14-public-native-high prior 1 rx0))
                            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))))
           :in-theory (union-theories '(s14-intake-kv-clock-p s14-intake-prefix-p
                                        s14-intake-age-two-state m5d-rkv-read-active
                                        s14-intake-kv-pc (:e equal) (:e nth) (:e bitp))
                                     (theory 'minimal-theory))
           :do-not-induct t)))
