; Recover the packed ISSUE address domain from the actual fitted cursor sample.
(in-package "SV")

(include-book "native-effect-issue-destination" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-active-coordinates" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local
 (defund s14-issue-schedule-extents-fit-p (pc pos)
   (let ((decoded (s14-progress-decode pc pos)))
     (and (<= (nth 3 decoded) 512)
          (<= (nth 4 decoded) 256)
          (<= (nth 5 decoded) 128)
          (implies (or (equal pc 38) (equal pc 39))
            (<= (nth 3 decoded) 32))))))

(local
 (defun s14-issue-position-extents-fit-p (pc n)
   (if (zp n) t
     (and (s14-issue-schedule-extents-fit-p pc (1- n))
          (s14-issue-position-extents-fit-p pc (1- n))))))

(local
 (defun s14-issue-site-extents-fit-p (n)
   (if (zp n) t
     (and (s14-issue-position-extents-fit-p (1- n) 128)
          (s14-issue-site-extents-fit-p (1- n))))))

(local
 (defthmd s14-check-all-104-sites-and-128-fitted-positions
   (s14-issue-site-extents-fit-p 104)
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-issue-site-extents-fit-p)) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-issue-schedule-extents-fit-at-any-checked-position
   (implies (and (natp pos) (natp n) (< pos n) (s14-issue-position-extents-fit-p pc n))
     (s14-issue-schedule-extents-fit-p pc pos))
   :hints (("Goal" :induct (s14-issue-position-extents-fit-p pc n)
     :in-theory (e/d (s14-issue-position-extents-fit-p natp) (s14-issue-schedule-extents-fit-p)))
    ("Subgoal *1/2" :cases ((equal pos (1- n)))))))

(local
 (defthmd s14-issue-fitted-extents-hold-at-each-checked-site
   (implies (and (natp pc) (natp n) (< pc n) (s14-issue-site-extents-fit-p n))
     (s14-issue-position-extents-fit-p pc 128))
   :hints (("Goal" :induct (s14-issue-site-extents-fit-p n)
     :in-theory (e/d (s14-issue-site-extents-fit-p natp) (s14-issue-position-extents-fit-p)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-issue-fitted-schedule-extents-fit-the-address-inputs
   (implies (and (natp pc) (< pc 104) (natp pos) (< pos 128))
     (s14-issue-schedule-extents-fit-p pc pos))
   :hints (("Goal"
     :use (s14-check-all-104-sites-and-128-fitted-positions
           (:instance s14-issue-fitted-extents-hold-at-each-checked-site (n 104))
           (:instance s14-issue-schedule-extents-fit-at-any-checked-position (n 128)))
     :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-cursor-list-projections
   (and (equal (nth 2 view) (caddr view))
        (equal (nth 3 view) (cadddr view))
        (equal (nth 4 view) (car (cddddr view)))
        (equal (nth 5 view) (cadr (cddddr view)))
        (equal (nth 6 view) (caddr (cddddr view)))
        (equal (nth 7 view) (cadddr (cddddr view)))
        (equal (nth 8 view) (car (cddddr (cddddr view)))))
   :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(defthmd s14-active-issue-cursor-digits-fit-the-packed-destination-domain
  (let ((pc (nth 2 view)) (age (nth 3 view)) (i (nth 4 view)) (j (nth 5 view))
        (k (nth 6 view)) (ell (nth 7 view)) (pos (nth 8 view)))
    (implies (s14-progress-domain view)
      (and (unsigned-byte-p 8 pc) (< pc 104) (natp age)
           (unsigned-byte-p 9 i) (unsigned-byte-p 8 j) (unsigned-byte-p 7 k)
           (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (< ell 5)
           (implies (member-equal pc '(38 39)) (< i 32)))))
  :hints (("Goal"
    :use ((:instance s14-issue-fitted-schedule-extents-fit-the-address-inputs
            (pc (nth 2 view)) (pos (nth 8 view))))
    :in-theory (union-theories '(s14-progress-domain s14-issue-schedule-extents-fit-p s14-issue-cursor-list-projections
           unsigned-byte-p integer-range-p natp member-equal
           (:e expt) (:e <) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-released-issue-address-samples-are-the-actual-old-cursor-digits
  (let* ((view (m5d-vg-cursor-view prior)) (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-progress-domain view) (s14-fitted-owner-inputs-known prior 1 rx))
      (and (equal (s14-control-sample :pc pre) (nth 2 view))
           (equal (s14-control-sample :age pre) (nth 3 view))
           (equal (s14-control-sample :i pre) (nth 4 view))
           (equal (s14-control-sample :j pre) (nth 5 view))
           (equal (s14-control-sample :k pre) (nth 6 view))
           (equal (s14-control-sample :ell pre) (nth 7 view))
           (equal (s14-control-sample :pos pre) (nth 8 view))
           (s14-issue-native-address-domain (nth 2 view) pre))))
  :hints (("Goal"
    :use ((:instance s14-active-issue-cursor-digits-fit-the-packed-destination-domain
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :pc))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :age))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :i))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :j))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :k))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :ell))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :pos)))
    :in-theory (union-theories '(s14-issue-native-address-domain
          s14-snapshot-classify-strobes unsigned-byte-p integer-range-p natp
          (:e s14-effect-coordinate-index) (:e strip-cars) (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-issue-domain-site-is-in-the-fitted-program
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal"
     :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-issue-address-program-covers-each-packed-pc
   (implies (and (unsigned-byte-p 8 pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-issue-domain-site-is-in-the-fitted-program (n 104)))
     :in-theory (e/d (unsigned-byte-p integer-range-p natp)
                    (s14-native-enable-site-range (s14-native-enable-site-range) member-equal))
     :do-not-induct t))))

(defthmd s14-each-released-issue-selects-the-actual-write-port-address
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view)) (ell (nth 7 view))
         (pre (s14-public-native-pre prior 1 rx))
         (port (nth (if (equal ell 4) 2 1) (s14-effect-store-site pc))))
    (implies (and (s14-progress-domain view) (equal age 2)
                  (s14-fitted-owner-inputs-known prior 1 rx))
      (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
           (equal (s14-issue-destination-address-from-the-port pc pre)
                  (s14-lane-address (nth port acl2::*s14-native-event-lanes*) t pre)))))
  :hints (("Goal"
    :use (s14-released-issue-address-samples-are-the-actual-old-cursor-digits
          (:instance s14-active-issue-cursor-digits-fit-the-packed-destination-domain
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-issue-address-program-covers-each-packed-pc
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-issue-all-104-physical-destinations-are-the-real-address-pins-of-the-same-port-that-later-writes
            (pre (s14-public-native-pre prior 1 rx)) (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
