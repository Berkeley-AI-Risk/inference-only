(in-package "SV")
(include-book "routed-tape-cold-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tape-pc0-source" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5d-tap-read-typed (prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (bitp rx) (m5d-tap-known-port :read 0 env) (m5d-tap-known-lanes :ra 9 env))))
(local (defthmd m5d-tap-native-sync-read-when-enabled
 (equal (m5d-tap-sync-response 1 ptr mem q p) (m5d-tap-bit-at ptr mem))
 :hints (("Goal" :in-theory (enable m5d-tap-sync-response m5d-tap-bit-at 4vec-?* 3vec-?* 3vec-fix)))))
(local (defthmd m5d-tap-read-position-in-range
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (and (natp pos) (< pos 128)))
 :hints (("Goal" :in-theory (e/d (s14-progress-domain unsigned-byte-p) (s14-progress-decode)) :do-not-induct t))))
(local (defthmd m5d-tap-ranged-index
 (implies (and (natp pos) (< pos 128) (natp p) (< p 9)) (m5d-tap-index-p pos p))
 :hints (("Goal" :in-theory (enable m5d-tap-index-p)))))
(local (defthmd m5d-tap-physical-position
 (implies (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
    (equal (nth 8 (m5d-vg-cursor-view prior)) pos))
 :hints (("Goal" :in-theory (enable nth)))))
(defthmd m5d-pc0-tape-read-captures-the-actual-prior-cell-in-all-nine-physical-ram-response-bits
 (let ((view (list 1 0 0 0 i j k ell pos limit)) (high (s14-public-native-high prior 1 rx)))
  (implies (and (natp p) (< p 9) (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
       (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx) (m5d-tap-read-typed prior rx))
    (equal (m5d-tap-q-bit p high) (m5d-tap-ram-bit pos p prior))))
 :hints (("Goal" :use ((:instance m5d-tape-native-read-signal-in-running-cursor-coordinates (pc 0) (age 0))
    (:instance m5d-tap-physical-position (pc 0) (age 0)) (:instance m5d-tap-read-position-in-range (pc 0) (age 0))
    (:instance m5d-tap-ranged-index)
    (:instance m5d-all-known-tape-lanes-cover-the-requested-lane (n 9) (kind :ra) (env (s14-public-native-base 1 rx prior)))
    m5d-tape-every-native-read-pointer-addresses-the-current-position
    m5d-token-tape-every-registered-response-bit-samples-the-real-prior-memory
    (:instance m5d-tap-bit-of-prior-native-ram (probe pos) (x p)))
    :in-theory (union-theories '(m5d-tap-read-typed m5d-tap-native-sync-read-when-enabled m5d-tap-scheduled-read
      natp (:e <) (:e equal) (:e natp)) (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-tap-returned-word (n physical rx)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-tap-returned-word (1- n) physical rx)
   (svex-env-lookup (m5d-tap-port-bit "tape_word" (1- n)) (m5d-kv-board-low physical rx)))))
(defthmd m5d-the-original-tape-word-output-on-the-next-clock-is-the-prior-position
 (let ((view (list 1 0 0 0 i j k ell pos limit)) (high (s14-public-native-high prior 1 rx)))
  (implies (and (natp n) (<= n 9) (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
       (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx) (m5d-tap-read-typed prior rx))
    (equal (m5d-tap-returned-word n high next-rx) (m5d-tap-stored-word pos n prior))))
 :hints (("Goal" :induct (m5d-tap-down n) :in-theory (e/d (m5d-tap-down m5d-tap-returned-word m5d-tap-stored-word)
    (m5d-vg-cursor-view m5d-vg-healthy-contacts m5d-vg-uncancelled s14-progress-domain m5d-tap-read-typed
      m5d-tap-ram-bit m5d-tap-q-bit 4vec-concat s14-public-native-high svex-env-lookup m5d-kv-board-low m5d-tap-port-bit)))
   ("Subgoal *1/2" :use ((:instance m5d-pc0-tape-read-captures-the-actual-prior-cell-in-all-nine-physical-ram-response-bits (p (1- n)))
       (:instance m5d-the-nine-original-tape-output-pins-are-the-prior-synchronous-result
        (p (1- n)) (prior (s14-public-native-high prior 1 rx)) (rx next-rx))))))
(defthmd m5d-the-original-routed-pc0-tape-output-equals-the-literal-m1-copy-operand-and-result
 (let* ((view (list 1 0 0 0 i j k ell pos limit)) (high (s14-public-native-high prior 1 rx))
        (tx (acl2::m5d-cursor-transaction 0 i j k ell pos ram rom tape))
        (word (m5d-tap-returned-word 9 high next-rx)))
  (implies (and (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view)
       (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx) (m5d-tap-read-typed prior rx)
       (< pos (len tape)) (integerp (nth pos tape)) (m5d-tap-valid-prefix tape prior))
     (and (equal (car tx) :copy) (equal (caadr tx) (list (list :tape pos) word))
          (equal (nth 2 tx) '(:token)) (equal (nth 3 tx) word))))
 :hints (("Goal" :use ((:instance m5d-the-original-tape-word-output-on-the-next-clock-is-the-prior-position (n 9))
    (:instance m5d-tap-read-position-in-range (pc 0) (age 0))
    (:instance m5d-tap-valid-prefix-necc (slot pos) (physical prior))
    (:instance acl2::m5d-literal-pc-zero-is-the-m1-tape-to-token-copy (acl2::i i) (acl2::j j) (acl2::k k)
                   (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape)))
   :in-theory (union-theories '(car-cons cdr-cons acl2::ifix nth (:e natp) (:e <) (:e zp) (:e binary-+)) (theory 'minimal-theory))
   :do-not-induct t)))

