(in-package "SV")
(include-book "routed-tape-native-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthm m5d-tap-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))
(local (defthmd m5d-tap-look-through-plane-truncation
 (implies (and (natp addr) (< addr 18432))
  (equal (m5d-tap-bit-at addr plane)
         (4vec (logbit addr (4vec->upper plane)) (logbit addr (4vec->lower plane)))))
 :hints (("Goal" :in-theory (enable m5d-tap-bit-at 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                    4vec-concat 2vec-p 2vec->val logbit bitops::logbitp-of-loghead-split)
                :do-not-induct t))))
(local (defthm m5d-tap-low-bit (equal (loghead 1 x) (acl2::bool->bit (logbitp 0 x)))
 :hints (("Goal" :use ((:instance bitops::loghead-1-of-logtail (n 0))) :in-theory (enable logbit)))))
(local (defthmd m5d-tap-one-physical-bit-after-writing-or-framing
 (implies (and (and (natp addr) (< addr 18432)) (and (natp write) (< write 18432)))
  (equal (m5d-tap-bit-at addr (if enabled (4vec-part-install write 1 old di) old))
   (if (and enabled (equal addr write)) (4vec-concat 1 di 0) (m5d-tap-bit-at addr old))))
 :hints (("Goal" :in-theory (e/d (m5d-tap-look-through-plane-truncation 4vec-concat 4vec-part-install
                                    4vec-rsh 4vec-shift-core 4vec-zero-ext 2vec-p 2vec->val logbit
        bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                                  (m5d-tap-bit-at (acl2::tau-system)))
                :do-not-induct t))))
(local (defthmd m5d-tap-bound-ram-bit
 (implies (and (natp addr) (< addr 18432))
  (equal (m5d-tap-bit-at addr (4vec-concat 18432 old 0)) (m5d-tap-bit-at addr old)))
 :hints (("Goal" :in-theory (e/d (m5d-tap-look-through-plane-truncation 4vec-concat logbit
                   bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split) (m5d-tap-bit-at))))))
(defun m5d-tap-pointer (slot lane) (+ (* 9 slot) lane))
(defun m5d-tap-index-p (slot lane)
 (and (natp slot) (< slot 2048) (natp lane) (< lane 9)))
(local (defthm m5d-tap-pointer-bounds
 (implies (m5d-tap-index-p slot lane)
   (and (natp (m5d-tap-pointer slot lane)) (< (m5d-tap-pointer slot lane) 18432)))
 :hints (("Goal" :in-theory (enable m5d-tap-pointer m5d-tap-index-p)))))
(local (defthmd m5d-tap-pointer-separates-slots
 (implies (and (m5d-tap-index-p a p) (m5d-tap-index-p b q))
  (equal (equal (m5d-tap-pointer a p) (m5d-tap-pointer b q)) (and (equal a b) (equal p q))))
 :hints (("Goal" :cases ((< a b) (< b a)) :in-theory (enable m5d-tap-index-p m5d-tap-pointer)))))
(defun m5d-tap-lanes-at (n env slot)
 (if (zp n) t (let ((lane (nfix (- 9 n))))
  (and (equal (svex-eval (m5d-tap-wa lane) env) (m5d-tap-pointer slot lane))
       (m5d-tap-lanes-at (1- n) env slot)))))
(defun m5d-tap-data-bit (p env) (4vec-concat 1 (svex-eval (m5d-tap-data p) env) 0))
(local (defthmd m5d-tap-inner-lane-update
 (implies (and (m5d-tap-index-p probe x) (m5d-tap-index-p slot p))
  (equal (m5d-tap-bit-at (m5d-tap-pointer probe x) (4vec-part-install (m5d-tap-pointer slot p) 1 old di))
         (if (and (equal probe slot) (equal x p)) (4vec-concat 1 di 0)
            (m5d-tap-bit-at (m5d-tap-pointer probe x) old))))
 :hints (("Goal" :use ((:instance m5d-tap-one-physical-bit-after-writing-or-framing
              (addr (m5d-tap-pointer probe x)) (write (m5d-tap-pointer slot p)) (enabled t))
             (:instance m5d-tap-pointer-separates-slots (a probe) (p x) (b slot) (q p)))
  :in-theory (union-theories '(m5d-tap-pointer-bounds) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-tap-lanes-update-one-word
 (implies (and (natp n) (<= n 9) (m5d-tap-index-p probe x) (m5d-tap-index-p slot 0)
               (m5d-tap-lanes-at n env slot))
   (equal (m5d-tap-bit-at (m5d-tap-pointer probe x) (m5d-tap-actual-lane-updates n env old))
         (if (and (equal probe slot) (<= (- 9 n) x)) (m5d-tap-data-bit x env)
              (m5d-tap-bit-at (m5d-tap-pointer probe x) old))))
 :hints (("Goal" :induct (m5d-tap-lanes-at n env slot)
   :in-theory (e/d (m5d-tap-lanes-at m5d-tap-actual-lane-updates m5d-tap-data-bit m5d-tap-index-p)
         (4vec-concat 4vec-part-install m5d-tap-bit-at m5d-tap-wa m5d-tap-pointer m5d-tap-data svex-eval)))
  ("Subgoal *1/2" :use ((:instance m5d-tap-inner-lane-update (p (nfix (- 9 n)))
       (di (svex-eval (m5d-tap-data (nfix (- 9 n))) env)) (old (m5d-tap-actual-lane-updates (1- n) env old))))))))
(defun m5d-tap-ram-bit (slot p physical)
 (m5d-tap-bit-at (m5d-tap-pointer slot p) (m5d-tap-physical-ram physical)))
(local (defthmd m5d-tap-bounded-prior-ram-bit
 (implies (m5d-tap-index-p probe x)
  (equal (m5d-tap-bit-at (m5d-tap-pointer probe x) (m5d-tap-physical-ram prior))
         (m5d-tap-bit-at (m5d-tap-pointer probe x) (m5d-tap-prior-ram prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-physical-ram m5d-tap-bound-ram-bit m5d-tap-pointer-bounds) (theory 'minimal-theory))))))
(local (defthmd m5d-tap-choose
 (implies (and (4vec-p a) (4vec-p b)) (and (equal (4vec-?* 1 a b) a) (equal (4vec-?* 0 a b) b)))
 :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 3vec-fix)))))
(local (defthmd m5d-tap-updates-4vec (implies (4vec-p old) (4vec-p (m5d-tap-actual-lane-updates n env old)))
  :hints (("Goal" :induct (m5d-tap-actual-lane-updates n env old) :in-theory (e/d (m5d-tap-actual-lane-updates) (4vec-part-install m5d-tap-wa m5d-tap-data svex-eval))))))
(local (defthmd m5d-tap-old-4vec (4vec-p (m5d-tap-prior-ram physical))
 :hints (("Goal" :in-theory (enable m5d-tap-prior-ram)))))
(local (defthmd m5d-tap-index-lane-natural
 (implies (m5d-tap-index-p probe x) (<= 0 x)) :hints (("Goal" :in-theory (enable m5d-tap-index-p)))))
(local (defthmd m5d-tap-bit-of-next-native-ram
 (implies (and (m5d-tap-index-p probe x) (equal (m5d-tap-physical-ram next) (4vec-concat 18432 contents 0)))
  (equal (m5d-tap-ram-bit probe x next) (m5d-tap-bit-at (m5d-tap-pointer probe x) contents)))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-ram-bit m5d-tap-bound-ram-bit m5d-tap-pointer-bounds) (theory 'minimal-theory))))))
(defthmd m5d-tap-bit-of-prior-native-ram
 (implies (m5d-tap-index-p probe x)
   (equal (m5d-tap-ram-bit probe x prior) (m5d-tap-bit-at (m5d-tap-pointer probe x) (m5d-tap-prior-ram prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-ram-bit m5d-tap-bounded-prior-ram-bit) (theory 'minimal-theory)))))
(defthmd m5d-token-tape-native-edge-writes-one-bit-and-frames-every-other-cell
 (let* ((env (s14-public-native-base 1 rx prior)) (write (svex-eval (m5d-tap-we) env)))
  (implies (and (bitp rx) (bitp write) (m5d-tap-index-p probe x) (m5d-tap-index-p slot 0)
                 (m5d-tap-lanes-at 9 env slot))
   (equal (m5d-tap-ram-bit probe x (s14-public-native-high prior 1 rx))
          (if (and (equal write 1) (equal probe slot))
            (m5d-tap-data-bit x env) (m5d-tap-ram-bit probe x prior)))))
 :hints (("Goal" :use (m5d-the-fitted-18432-bit-token-ram-advances-through-its-nine-native-write-lanes
    (:instance m5d-tap-bit-of-next-native-ram (next (s14-public-native-high prior 1 rx))
           (contents (4vec-?* (svex-eval (m5d-tap-we) (s14-public-native-base 1 rx prior))
              (m5d-tap-actual-lane-updates 9 (s14-public-native-base 1 rx prior) (m5d-tap-prior-ram prior)) (m5d-tap-prior-ram prior))))
        m5d-tap-bit-of-prior-native-ram
    (:instance m5d-tap-lanes-update-one-word (n 9) (env (s14-public-native-base 1 rx prior)) (old (m5d-tap-prior-ram prior))))
  :in-theory (union-theories '(
          bitp (:e natp) (:e <) (:e unary--) (:e binary-+) m5d-tap-index-lane-natural m5d-tap-choose m5d-tap-updates-4vec m5d-tap-old-4vec)
             (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-tap-stored-word (slot n physical)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-tap-stored-word slot (1- n) physical) (m5d-tap-ram-bit slot (1- n) physical))))
(defun m5d-tap-written-word (n env)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-tap-written-word (1- n) env) (m5d-tap-data-bit (1- n) env))))
(defthmd m5d-native-nine-bit-tape-word-writes-and-frames-all-2048-physical-slots
 (let* ((env (s14-public-native-base 1 rx prior)) (write (svex-eval (m5d-tap-we) env)))
  (implies (and (bitp rx) (bitp write) (natp n) (<= n 9) (m5d-tap-index-p probe 0) (m5d-tap-index-p slot 0)
                 (m5d-tap-lanes-at 9 env slot))
   (equal (m5d-tap-stored-word probe n (s14-public-native-high prior 1 rx))
          (if (and (equal write 1) (equal probe slot))
            (m5d-tap-written-word n env) (m5d-tap-stored-word probe n prior)))))
 :hints (("Goal" :induct (m5d-tap-stored-word probe n prior)
   :in-theory (e/d (m5d-tap-stored-word m5d-tap-written-word m5d-tap-index-p)
      (4vec-concat s14-public-native-base s14-public-native-high m5d-tap-lanes-at m5d-tap-we m5d-tap-ram-bit svex-eval m5d-tap-data-bit)))
  ("Subgoal *1/2" :use ((:instance m5d-token-tape-native-edge-writes-one-bit-and-frames-every-other-cell (x (1- n)))))))

