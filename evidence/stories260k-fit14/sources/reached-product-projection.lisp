(in-package "ACL2")
(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-projections" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-run-plan tp-run-block tp-read tp-write tp-decode
             tp-count tp-transaction s14-reference-span s14-reference-span-is-the-m1-block-suffix
             m5d-computational-prefix-at-site m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-head
             s14-stage-project-plan s14-stage-projection tp-project s14-reset-layer-entry s14-m1-layer-state (tau-system))))
(local (defthmd m5dp-omitted-bank-is-never-selected
 (implies (and bank (s14-body-does-not-write-bank body bank)) (not (equal (caadr (nth i body)) bank)))
 :hints (("Goal" :induct (nth i body) :in-theory (enable s14-body-does-not-write-bank nth)))))
(defthmd m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
 (implies (and bank (not (member-eq bank '(:rom :tape))) (s14-body-does-not-write-bank (cadr block) bank))
    (equal (tp-read (list bank q) (s14-reference-span n i block ram rom tape) rom tape)
           (tp-read (list bank q) ram rom tape)))
 :hints (("Goal" :induct (s14-reference-span n i block ram rom tape) :in-theory (enable s14-reference-span))
         ("Subgoal *1/2" :use (s14-m1-decode-and-transaction-preserve-destination-bank
                     (:instance m5dp-omitted-bank-is-never-selected (body (cadr block))
                        (i (mod (nfix i) (max 1 (len (cadr block)))))))
                :in-theory (enable s14-reference-span s14-indexed-scratch-read-ignores-other-banks)
                :do-not-induct t)))
(local (defthmd m5dp-the-native-projection-mac-follows-its-literal-clear-block
 (implies (member-equal pc '(54 85))
   (let* ((w (if (equal pc 54) :wo :w2)) (s (s14-stage-projection w)) (bank (nth 4 s))
          (plan (s14-stage-project-plan w ell pos)) (before (take (car s) (tp-layer ell pos))))
     (and (equal (m5d-source-block pc ell pos) (cadr plan))
          (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos)) (append before (list (car plan))))
          (s14-body-does-not-write-bank (cadr (cadr plan)) bank)
          (s14-plan-does-not-write-bank (list (car plan)) bank))))
 :hints (("Goal" :cases ((equal pc 54) (equal pc 85))
   :in-theory (enable m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region m5d-layout
           tp-layer tp-rms tp-project tp-attend tp-rope tp-block s14-stage-project-plan s14-stage-projection
           s14-body-does-not-write-bank s14-plan-does-not-write-bank take nth nthcdr)
   :do-not-induct t))))
(defthmd m5dp-reached-output-projection-and-down-projection-mac-read-an-a16-input
 (implies (and (member-equal pc '(54 85)) (natp ell) (< ell 5) (natp pos) (< pos 128) (natp j)
               (< j (if (equal pc 54) 64 172)))
    (let* ((bank (if (equal pc 54) :att :gate)) (rom (stories260k-fixed-rom))
           (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
       (signed-byte-p 16 (tp-read (list bank j) ram rom tape))))
 :hints (("Goal" :cases ((equal pc 54) (equal pc 85))
    :use (m5dp-the-native-projection-mac-follows-its-literal-clear-block
         (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (rom (stories260k-fixed-rom)))
         (:instance s14-every-projection-reads-an-a16-lane-at-its-own-entry (i j) (w (if (equal pc 54) :wo :w2))))
   :in-theory (e/d (s14-stage-projection m5d-run-plan-append s14-projection-entry s14-m1-layer-state
               m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
               s14-any-unwritten-array-survives-a-real-m1-plan)
             (take signed-byte-p s14-stage-project-plan s14-body-does-not-write-bank s14-plan-does-not-write-bank))
    :do-not-induct t)))

