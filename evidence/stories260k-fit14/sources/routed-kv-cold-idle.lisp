(in-package "SV")
(include-book "routed-kv-cold-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))

(defun m5d-rkv-idle-guard ()
 (m5d-vg-test '=== (car (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 0))
(defun m5d-rkv-idle-difference (v b)
 (s14-public-bit-difference (svex-rewrite-top (svex-call '? (list (m5d-rkv-idle-guard)
   (m5d-kv-pre-pin (m5d-kv-contact-enable v b)) 0))) 0))
(defun m5d-rkv-idle-mask (v b)
 (m5d-vg-masks (svexlist-variable-mask-alist (list (m5d-rkv-idle-difference v b)))))

(local (defthmd m5d-rkv-guarded-zero
 (implies (and (equal (svex-eval guard env) 1) (svar-boolmasks-p mask) (svex-env-boolmasks-ok env mask)
    (s14-snapshot-verified-proof (s14-public-bit-difference (svex-rewrite-top (svex-call '? (list guard actual 0))) 0) mask proof))
  (equal (svex-eval actual env) 0))
 :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (svex-rewrite-top (svex-call '? (list guard actual 0)))) (rhs 0) (masks mask)))
    :in-theory (e/d (svex-rewrite-top-correct svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)
      (s14-public-bit-difference s14-snapshot-verified-proof svar-boolmasks-p svex-env-boolmasks-ok svex-rewrite-top svex-call))
    :do-not-induct t))))
(defun m5d-rkv-certify-idle-port (v bank name)
 (declare (xargs :mode :program))
 (b* ((mask (m5d-rkv-idle-mask v bank)) (proof (s14-public-proof-for-difference (m5d-rkv-idle-difference v bank) mask))
      (pin `(m5d-kv-pre-pin (m5d-kv-contact-enable ,v ,bank))))
   `(defthmd ,name
    (implies (and (equal (svex-eval (m5d-rkv-idle-guard) env) 1) (svex-env-boolmasks-ok env (m5d-rkv-idle-mask ,v ,bank)))
     (equal (svex-eval ,pin env) 0))
    :hints (("Goal" :use ((:instance m5d-rkv-guarded-zero (guard (m5d-rkv-idle-guard)) (actual ,pin)
                    (mask (m5d-rkv-idle-mask ,v ,bank)) (proof ',proof)))
       :in-theory (union-theories '((:e m5d-kv-pre-pin) (:e m5d-kv-contact-enable) (:e m5d-rkv-idle-guard) (:e m5d-rkv-idle-mask)
            (:e svar-boolmasks-p) (:e svex-call) (:e svex-rewrite-top) (:e s14-public-bit-difference)
            (:e s14-snapshot-verified-proof)) (theory 'minimal-theory)) :do-not-induct t)))))
(make-event (value (m5d-rkv-certify-idle-port nil 0 'm5d-rkv-idle-k-0)))
(make-event (value (m5d-rkv-certify-idle-port nil 1 'm5d-rkv-idle-k-1)))
(make-event (value (m5d-rkv-certify-idle-port t 0 'm5d-rkv-idle-v-0)))
(make-event (value (m5d-rkv-certify-idle-port t 1 'm5d-rkv-idle-v-1)))
(local (defthmd m5d-rkv-idle-busy-field
 (equal (svex-eval (car (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (car (m5d-vg-cursor-view env)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-prior-terms m5d-vg-cursor-view s14-public-read-fields)
        (s14-public-previous-term svex-eval))))))
(local (defthmd m5d-rkv-idle-comparison
 (equal (svex-eval (m5d-vg-test '=== a 0) env) (if (equal (svex-eval a env) 0) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                           4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(defthmd m5d-native-idle-disables-all-four-kv-write-enables
 (implies (and (booleanp v) (bitp bank) (equal (car (m5d-vg-cursor-view prior)) 0)
     (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-idle-mask v bank)))
  (equal (m5d-kv-probe-bit (m5d-kv-contact-enable v bank) prior rx) 0))
 :hints (("Goal" :cases ((equal v t) (equal bank 0))
   :in-theory (union-theories '(booleanp bitp m5d-kv-probe-bit m5d-rkv-idle-guard m5d-rkv-idle-busy-field
     m5d-rkv-idle-comparison m5d-vg-view-reads-the-actual-prior-registers
     m5d-rkv-idle-v-0 m5d-rkv-idle-v-1 m5d-rkv-idle-k-0 m5d-rkv-idle-k-1 (:e equal))
    (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd m5d-rkv-idle-no-write
 (equal (4vec-concat 16384 (4vec-?* 0 action old) 0) (4vec-concat 16384 old 0))
 :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?*)))))
(local (defthmd m5d-rkv-discard-an-already-truncated-low-part
 (equal (4vec-concat 16384 (4vec-concat 16384 old 0) (4vec-x)) (4vec-concat 16384 old (4vec-x)))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val)))))
(local (defthmd m5d-rkv-idle-preserves-each-raw-word-bit
 (implies (and (booleanp v) (bitp bank) (bitp rx) (natp plane) (< plane 16)
     (equal (car (m5d-vg-cursor-view prior)) 0)
     (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-idle-mask v bank)))
  (equal (m5d-rkv-ram-bit v bank plane row (s14-public-native-high prior 1 rx)) (m5d-rkv-ram-bit v bank plane row prior)))
 :hints (("Goal" :use (m5d-every-routed-kv-plane-is-its-physical-write-port-transition
                      m5d-native-idle-disables-all-four-kv-write-enables)
   :in-theory (union-theories '(m5d-rkv-ram-bit m5d-rkv-idle-no-write m5d-rkv-discard-an-already-truncated-low-part)
                (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-rkv-idle-frames-all-16-ram-bits
 (implies (and (booleanp v) (bitp bank) (bitp rx) (natp n) (<= n 16) (equal (car (m5d-vg-cursor-view prior)) 0)
     (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-idle-mask v bank)))
  (equal (m5d-rkv-ram-word v bank n row (s14-public-native-high prior 1 rx)) (m5d-rkv-ram-word v bank n row prior)))
 :hints (("Goal" :induct (m5d-rkv-ram-word v bank n row prior)
       :in-theory (e/d (m5d-rkv-ram-word m5d-rkv-idle-preserves-each-raw-word-bit)
         (m5d-rkv-ram-bit m5d-vg-cursor-view s14-public-native-high s14-public-native-base svex-env-boolmasks-ok m5d-rkv-idle-mask 4vec-concat))))))
(defun m5d-rkv-idle-typing (prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (svex-env-boolmasks-ok env (m5d-rkv-idle-mask nil 0)) (svex-env-boolmasks-ok env (m5d-rkv-idle-mask nil 1))
       (svex-env-boolmasks-ok env (m5d-rkv-idle-mask t 0)) (svex-env-boolmasks-ok env (m5d-rkv-idle-mask t 1)))))
(local (defthmd m5d-rkv-all-idle-ports-are-typed
 (implies (and (booleanp v) (bitp bank) (m5d-rkv-idle-typing prior rx))
    (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-rkv-idle-mask v bank)))
 :hints (("Goal" :cases ((equal v t) (equal bank 0))
      :in-theory (union-theories '(m5d-rkv-idle-typing booleanp bitp (:e equal)) (theory 'minimal-theory))))))
(defthmd m5d-native-idle-frames-every-four-valued-kv-word
 (implies (and (booleanp v) (bitp rx) (equal (car (m5d-vg-cursor-view prior)) 0) (m5d-rkv-idle-typing prior rx))
   (equal (m5d-rkv-logical-word v e p x (s14-public-native-high prior 1 rx)) (m5d-rkv-logical-word v e p x prior)))
 :hints (("Goal" :use ((:instance m5d-rkv-idle-frames-all-16-ram-bits (n 16) (bank (m5d-rkv-bank e)) (row (m5d-kv-row e p x)))
                       (:instance m5d-rkv-all-idle-ports-are-typed (bank (m5d-rkv-bank e))))
     :in-theory (union-theories '(m5d-rkv-logical-word m5d-rkv-bank bitp (:e equal) (:e natp) (:e <)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-rkv-idle-frames-each-live-address
 (implies (and (bitp rx) (equal (car (m5d-vg-cursor-view prior)) 0) (m5d-rkv-idle-typing prior rx)
               (m5d-rkv-before q new-f) (<= new-f f) (m5d-rkv-valid-prefix f prior ram))
   (m5d-rkv-agrees q (s14-public-native-high prior 1 rx) ram))
 :hints (("Goal" :use ((:instance m5d-rkv-valid-prefix-necc (frontier f))
        (:instance m5d-native-idle-frames-every-four-valued-kv-word (v (car q)) (e (cadr q)) (p (caddr q)) (x (cadddr q))))
    :in-theory (e/d (m5d-rkv-before m5d-rkv-agrees) (m5d-rkv-logical-word m5d-rkv-m1-word m5d-rkv-index-p m5d-rkv-store-ordinal
       m5d-rkv-idle-typing m5d-vg-cursor-view s14-public-native-high)) :do-not-induct t))))
(defthmd m5d-physical-idle-edges-preserve-the-valid-native-cache-for-the-next-cached-step
 (implies (and (bitp rx) (equal (car (m5d-vg-cursor-view prior)) 0) (m5d-rkv-idle-typing prior rx)
               (<= new-f f) (m5d-rkv-valid-prefix f prior ram))
   (m5d-rkv-valid-prefix new-f (s14-public-native-high prior 1 rx) ram))
 :hints (("Goal" :use ((:instance (:definition m5d-rkv-valid-prefix) (frontier new-f) (prior (s14-public-native-high prior 1 rx)))
    (:instance m5d-rkv-idle-frames-each-live-address (q (m5d-rkv-valid-prefix-witness new-f (s14-public-native-high prior 1 rx) ram))))
       :in-theory (theory 'minimal-theory) :do-not-induct t)))

