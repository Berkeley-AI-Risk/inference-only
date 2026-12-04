(in-package "SV")
(include-book "native-slow-age-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-original-live-coordinate-has-a-seven-bit-age
  (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
   (and (unsigned-byte-p 7 age) (acl2::m5d-hardware-coordinate-p pc ell pos limit)))
  :hints (("Goal"
    :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-pc-slot acl2::tp-slot
                     unsigned-byte-p integer-range-p)
                     (acl2::m5d-hardware-coordinate-p acl2::m5d-within-block
                      acl2::m5d-source-block acl2::m5d-pc-dim))
    :do-not-induct t))))

(local
 (defthmd s14-exact-ten-field-cursor-can-be-reassembled
  (let ((x (m5d-vg-cursor-view prior)))
   (equal (list (nth 0 x) (nth 1 x) (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x)
                       (nth 6 x) (nth 7 x) (nth 8 x) (nth 9 x)) x))
  :hints (("Goal"
    :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields
                 (:e nth) nth (:e zp) (:e endp) (:e car) (:e cdr)
                 car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exact-running-ten-field-cursor-can-be-reassembled
  (let ((x (m5d-vg-cursor-view prior)))
   (implies (and (equal (nth 0 x) 1) (equal (nth 1 x) 0))
    (equal (list 1 0 (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x)
                     (nth 6 x) (nth 7 x) (nth 8 x) (nth 9 x)) x)))
  :hints (("Goal" :use (s14-exact-ten-field-cursor-can-be-reassembled)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-slow-first-cursor-word-is-the-previous-busy
   (equal (car x) (nth 0 x))
   :hints (("Goal" :in-theory (enable nth)))))
(defthmd s14-running-real-iterative-clock-preserves-the-original-next-age-model
 (b* ((view (m5d-vg-cursor-view prior))
      (busy (nth 0 view)) (fault (nth 1 view)) (pc (nth 2 view)) (age (nth 3 view))
      (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view)) (ell (nth 7 view))
      (pos (nth 8 view)) (limit (nth 9 view))
      (next (acl2::m5d-pc-target pc age i j k ell pos limit))
      (engine (if rootp :isqrt :div))
      (env (s14-public-native-base 1 rx prior)))
  (implies (and (booleanp rootp) (bitp rx) (equal (s14-public-real-permit prior 1 rx) 1)
                (s14-cursor-slow-control-inputs-known env)
                (equal busy 1) (equal fault 0)
                (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                (acl2::m5d-slow-model-cursor-status engine view (s14-fitted-slow-control-view rootp prior)))
   (acl2::m5d-slow-model-cursor-status engine next
                (s14-fitted-slow-control-view rootp (s14-public-native-high prior 1 rx)))))
 :hints (("Goal"
   :use ((:instance s14-original-live-coordinate-has-a-seven-bit-age
                      (pc (nth 2 (m5d-vg-cursor-view prior)))
                      (age (nth 3 (m5d-vg-cursor-view prior)))
                      (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                      (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                      (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
         (:instance s14-each-qualified-real-edge-follows-the-old-or-restarted-iterative-deadline (rst 1))
         (:instance acl2::m5d-slow-clock-aged-status-follows-literally-the-next-source-cursor
                      (acl2::engine (if rootp :isqrt :div))
                      (acl2::words (s14-fitted-slow-control-view rootp prior))
                      (acl2::pc (nth 2 (m5d-vg-cursor-view prior)))
                      (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
                      (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
                      (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
                      (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior)))))
   :in-theory (union-theories '(s14-exact-running-ten-field-cursor-can-be-reassembled
                    s14-slow-first-cursor-word-is-the-previous-busy
                    (:e bitp) (:e member-equal) (:e nth) car-cons cdr-cons)
                    (theory 'minimal-theory))
   :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))
