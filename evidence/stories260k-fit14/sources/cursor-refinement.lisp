(in-package "SV")
(include-book "cursor-native" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-budget" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable s14-progress-row s14-progress-decode s14-progress-domain m5d-model-decode-row
  acl2::m5d-logical-cursor acl2::m5d-pc-index acl2::m5d-flat-index acl2::m5d-pc-dim acl2::m5d-pc-slot
  acl2::m5d-pc-class acl2::m5d-pc-target m5d-physical-clock-class m5d-physical-clock-target
  acl2::m5d-first-pc acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-source-block acl2::m5d-layout
  acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p acl2::m5d-next-block-site acl2::m5d-clock-budget acl2::m5d-next-program-cursor)))
(local (defthm m5d-coded-slot
 (equal (if (member-equal (s14-op-code op *s14-operation-order*) '(9 11)) 128 8) (acl2::tp-slot op))
 :hints (("Goal" :in-theory (enable s14-op-code acl2::tp-slot)))))
(defun m5d-clock-signals-p (d pc ell pos)
 (and (equal (if (member-equal (car d) '(9 11)) 128 8) (acl2::m5d-pc-slot pc ell pos))
      (equal (nth 1 d) (acl2::m5d-first-pc pc))
      (equal (nth 2 d) (s14-b (equal (1+ (acl2::m5d-within-block pc)) (acl2::m5d-body-width pc))))
      (equal (nth 3 d) (acl2::m5d-pc-dim pc ell pos 0))
      (equal (nth 4 d) (acl2::m5d-pc-dim pc ell pos 1))
      (equal (nth 5 d) (acl2::m5d-pc-dim pc ell pos 2))))
(local (defthm m5d-model-clock-signals-p
 (m5d-clock-signals-p (m5d-model-decode-row pc ell pos) pc ell pos)
 :hints (("Goal" :use ((:instance m5d-coded-slot (op (car (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos))))))) :in-theory (e/d (m5d-clock-signals-p m5d-model-decode-row acl2::m5d-pc-slot acl2::m5d-pc-dim acl2::m5d-first-pc acl2::m5d-within-block acl2::m5d-body-width)
   (s14-op-code acl2::tp-slot m5d-coded-slot)))))) 
(defthm m5d-clock-signals-from-routed-decoder
 (implies (acl2::m5d-hardware-coordinate-p pc ell pos limit) (m5d-clock-signals-p (s14-progress-decode pc pos) pc ell pos))
 :hints (("Goal" :use (m5d-live-fitted-decode-is-the-actual-cursor-block)
      :in-theory (e/d (acl2::m5d-hardware-coordinate-p) (m5d-clock-signals-p)))) :rule-classes nil)
(defthm m5d-running-hardware-has-the-source-coordinate
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
   (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (m5d-clock-signals-p (s14-progress-decode pc pos) pc ell pos)))
 :hints (("Goal" :use (m5d-clock-signals-from-routed-decoder)
    :in-theory (enable s14-progress-domain m5d-clock-signals-p acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)
    :do-not-induct t)) :rule-classes nil)
(defun m5d-block-action (pc ell pos limit)
 (cond ((equal pc 103) :done) ((not (equal pc 89)) :block) ((< ell 4) :layer) ((< pos limit) :position) (t :head)))
(local (defthm m5d-open-last-condition
 (implies (and (natp off) (posp width) (< off width))
  (equal (equal (s14-b (equal (1+ off) width)) 0) (< (1+ off) width)))))
(local (defthm m5d-open-slot-condition
 (implies (and (natp age) (integerp slot) (< age slot))
          (equal (not (equal (1+ age) slot)) (< (1+ age) slot)))))
(local (defthm m5d-source-slot-integer (integerp (acl2::m5d-pc-slot pc ell pos))
 :hints (("Goal" :in-theory (enable acl2::m5d-pc-slot acl2::tp-slot))) :rule-classes :type-prescription))
(local (defthm m5d-body-offset-small
 (implies (acl2::m5d-hardware-coordinate-p pc ell pos limit)
      (and (natp (acl2::m5d-within-block pc)) (posp (acl2::m5d-body-width pc))
           (< (acl2::m5d-within-block pc) (acl2::m5d-body-width pc))))
 :hints (("Goal" :use ((:instance acl2::m5d-source-current-block-and-extents (acl2::pc pc)
   (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))) :in-theory (theory 'minimal-theory))) :rule-classes nil))
(local (defthm m5d-port-tests
 (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (m5d-clock-signals-p d pc ell pos))
   (and (equal (not (equal (1+ age) (if (member-equal (car d) '(9 11)) 128 8))) (< (1+ age) (acl2::m5d-pc-slot pc ell pos)))
        (equal (equal (nth 2 d) 0) (< (1+ (acl2::m5d-within-block pc)) (acl2::m5d-body-width pc)))
        (equal (nth 3 d) (acl2::m5d-pc-dim pc ell pos 0)) (equal (nth 4 d) (acl2::m5d-pc-dim pc ell pos 1))
        (equal (nth 5 d) (acl2::m5d-pc-dim pc ell pos 2))))
 :hints (("Goal" :use (m5d-body-offset-small
           (:instance m5d-open-slot-condition (slot (acl2::m5d-pc-slot pc ell pos)))
           (:instance m5d-open-last-condition (off (acl2::m5d-within-block pc)) (width (acl2::m5d-body-width pc))))
   :in-theory (e/d (acl2::m5d-live-coordinate-p m5d-clock-signals-p) (s14-b m5d-open-last-condition m5d-open-slot-condition))
   :do-not-induct t)) :rule-classes nil))
(local (defthm m5d-class-of-agreeing-ports
 (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (m5d-clock-signals-p d pc ell pos))
  (let ((c (acl2::m5d-pc-class pc age i j k ell pos)))
   (equal (m5d-physical-clock-class (list 1 0 pc age i j k ell pos limit) d) (if (equal c :retire) (m5d-block-action pc ell pos limit) c))))
 :hints (("Goal" :use (m5d-port-tests) :in-theory (union-theories '(m5d-physical-clock-class acl2::m5d-pc-class m5d-block-action acl2::car-cons acl2::cdr-cons (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t)) :rule-classes nil))
(local (defthm m5d-source-class-enumeration
  (member-equal (acl2::m5d-pc-class pc age i j k ell pos) '(:age :within :k :j :i :retire))
  :hints (("Goal" :in-theory (enable acl2::m5d-pc-class))) :rule-classes nil))
(local (defthm m5d-signal-first (implies (m5d-clock-signals-p d pc ell pos) (equal (nth 1 d) (acl2::m5d-first-pc pc)))
 :hints (("Goal" :in-theory (enable m5d-clock-signals-p))) :rule-classes nil))
(defthm m5d-agreeing-ports-take-the-exact-source-clock
 (let ((s (list 1 0 pc age i j k ell pos limit)) (tgt (acl2::m5d-pc-target pc age i j k ell pos limit)))
  (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (m5d-clock-signals-p d pc ell pos))
  (and (equal (m5d-physical-clock-target s d) tgt) (equal (equal (m5d-physical-clock-class s d) :done) (equal (car tgt) 0)))))
 :hints (("Goal" :use (m5d-class-of-agreeing-ports m5d-source-class-enumeration m5d-signal-first)
   :cases ((equal (acl2::m5d-pc-class pc age i j k ell pos) :retire))
   :in-theory (e/d (acl2::m5d-pc-target m5d-physical-clock-target m5d-block-action acl2::m5d-next-block-site) (m5d-clock-signals-p))
   :do-not-induct t)) :rule-classes nil)
(defthm m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (row (s14-progress-row s status)) (o (car row)) (tgt (cadr row))
        (old (acl2::m5d-logical-cursor s)) (new (acl2::m5d-logical-cursor tgt)))
  (implies (and (s14-progress-domain s) (unsigned-byte-p 9 status) (equal (nth 5 o) 0) (equal (nth 6 o) 0))
    (and (equal new (acl2::m5d-next-program-cursor old)) (equal (acl2::m5d-clock-budget new) (1- (acl2::m5d-clock-budget old)))
         (equal (nth 4 o) (s14-b (equal (car tgt) 0))) (equal tgt (acl2::m5d-pc-target pc age i j k ell pos limit)))))
 :hints (("Goal" :use (m5d-actual-clean-clock-takes-the-decoded-transition m5d-running-hardware-has-the-source-coordinate
                (:instance m5d-agreeing-ports-take-the-exact-source-clock (d (s14-progress-decode pc pos)))
                (:instance acl2::m5d-target-projects-to-the-next-source-clock (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
                (:instance acl2::m5d-decoded-clock-decrements-source-budget (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
    :in-theory (theory 'minimal-theory))) :rule-classes nil)








