(in-package "SV")
(include-book "routed-kv-cached-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun m5d-tap-register-key (name) (s14-public-register-key (cons "tape_ram" name)))
(defun m5d-tap-storage-var () (svex-var (m5d-tap-register-key "ram_MEM")))
(defun m5d-tap-response-var () (svex-var (m5d-tap-register-key "bp_reg_sync")))
(defun m5d-tap-next-mem () (svex-rewrite-top (s14-public-limit-term 18432 (m5d-kv-specialize (s14-public-register-form (cons "tape_ram" "ram_MEM"))))))
(defun m5d-tap-response-bit-term (p)
 (svex-rewrite-top (s14-public-limit-term 1 (svex-call 'rsh (list (nfix p)
   (m5d-kv-specialize (s14-public-register-form (cons "tape_ram" "bp_reg_sync"))))))))
(defun m5d-tap-port-bit (bus p) (concatenate 'string "chip/service/" bus "[" (str::natstr p) "]"))
(defun m5d-tap-old-response-bit (p)
 (svex-rewrite-top (svex-call 'rsh (list (nfix p) (m5d-tap-response-var)))))
(defun m5d-tap-write-nodes (n action)
 (if (zp n) action (m5d-tap-write-nodes (1- n) (nth 3 action))))

(defun m5d-tap-lane-node (p)
 (m5d-tap-write-nodes (nfix p) (nth 2 (nth 2 (m5d-tap-next-mem)))))
(defun m5d-tap-wa (p) (nth 1 (m5d-tap-lane-node p)))
(defun m5d-tap-ra (p) (nth 1 (nth 2 (nth 2 (m5d-tap-response-bit-term p)))))
(defun m5d-tap-we () (nth 1 (nth 2 (m5d-tap-next-mem))))
(defun m5d-tap-data (p) (nth 4 (m5d-tap-lane-node p)))
(defun m5d-tap-lane-writes (n)
 (if (zp n) (m5d-tap-storage-var)
  (let ((p (nfix (- 9 n))))
   (svex-call 'partinst (list (m5d-tap-wa p) 1 (m5d-tap-lane-writes (1- n)) (m5d-tap-data p))))))
(defun m5d-tap-resolved-memory ()
 (s14-public-limit-term 18432 (svex-call '?* (list (m5d-tap-we) (m5d-tap-lane-writes 9) (m5d-tap-storage-var)))))
(defun m5d-tap-resolved-response (p)
 (s14-public-limit-term 1 (svex-call '?* (list (m5d-kv-pre-pin "chip/service/tape_read_Z")
   (svex-call 'partsel (list (m5d-tap-ra p) 1 (svex-call 'concat (list 18432 (m5d-tap-storage-var) (svex-quote (4vec-x))))))
   (m5d-tap-old-response-bit p)))))
(defun m5d-tap-do-is-prior-q (p)
 (hons-equal (m5d-kv-pre-pin (m5d-tap-port-bit "tape_word" p))
             (svex-rewrite-top (s14-public-limit-term 1 (m5d-tap-old-response-bit p)))))
(defun m5d-tap-response-shapes (n)
 (if (zp n) t
  (let ((p (1- n))) (and (hons-equal (m5d-tap-response-bit-term p) (m5d-tap-resolved-response p))
       (m5d-tap-do-is-prior-q p) (svex-lookup (m5d-tap-port-bit "tape_word" p) (cadr (s14-machine-tables)))
       (m5d-tap-response-shapes p)))))

(assert-event (hons-equal (m5d-tap-next-mem) (m5d-tap-resolved-memory)))
(assert-event (m5d-tap-response-shapes 9))
(local (defthmd m5d-tap-response-shape-at
 (implies (and (natp p) (natp n) (< p n) (m5d-tap-response-shapes n))
  (and (equal (m5d-tap-response-bit-term p) (m5d-tap-resolved-response p))
       (m5d-tap-do-is-prior-q p) (svex-lookup (m5d-tap-port-bit "tape_word" p) (cadr (s14-machine-tables)))))
 :hints (("Goal" :induct (m5d-tap-response-shapes n)
   :in-theory (e/d (m5d-tap-response-shapes hons-equal) (m5d-tap-response-bit-term m5d-tap-resolved-response
     m5d-tap-do-is-prior-q m5d-tap-port-bit s14-machine-tables svex-lookup))))))
(defthmd m5d-all-nine-tape-response-registers-and-original-data-pins-are-physical
 (implies (and (natp p) (< p 9))
  (and (equal (m5d-tap-response-bit-term p) (m5d-tap-resolved-response p))
    (equal (m5d-kv-pre-pin (m5d-tap-port-bit "tape_word" p))
           (svex-rewrite-top (s14-public-limit-term 1 (m5d-tap-old-response-bit p))))
    (svex-lookup (m5d-tap-port-bit "tape_word" p) (cadr (s14-machine-tables)))))
 :hints (("Goal" :use ((:instance m5d-tap-response-shape-at (n 9)))
   :in-theory (union-theories '(m5d-tap-do-is-prior-q hons-equal (:e m5d-tap-response-shapes) (:e natp))
                              (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-tap-prior-ram (physical) (svex-env-lookup (m5d-tap-register-key "ram_MEM") physical))
(defun m5d-tap-prior-q (physical) (svex-env-lookup (m5d-tap-register-key "bp_reg_sync") physical))
(defun m5d-tap-physical-ram (physical) (4vec-concat 18432 (m5d-tap-prior-ram physical) 0))
(defun m5d-tap-q-bit (p physical) (4vec-concat 1 (4vec-rsh (nfix p) (m5d-tap-prior-q physical)) 0))
(defun m5d-tap-actual-lane-updates (n env old)
 (if (zp n) old
  (let ((p (nfix (- 9 n)))) (4vec-part-install (svex-eval (m5d-tap-wa p) env) 1
                          (m5d-tap-actual-lane-updates (1- n) env old) (svex-eval (m5d-tap-data p) env)))))
(local (defthmd m5d-tap-limit-eval
 (implies (natp w) (equal (svex-eval (s14-public-limit-term w x) env) (4vec-concat w (svex-eval x env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))
(local (defthmd m5d-tap-rsh-eval
 (implies (natp w) (equal (svex-eval (svex-call 'rsh (list w x)) env) (4vec-rsh w (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))
(local (defthmd m5d-tap-env-variable (equal (svex-eval (svex-var var) env) (svex-env-lookup var env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-tap-partinst-eval
 (equal (svex-eval (svex-call 'partinst (list index 1 old data)) env)
    (4vec-part-install (svex-eval index env) 1 (svex-eval old env) (svex-eval data env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-tap-all-vendor-lanes
 (equal (svex-eval (m5d-tap-lane-writes n) env)
     (m5d-tap-actual-lane-updates n env (svex-eval (m5d-tap-storage-var) env)))
 :hints (("Goal" :induct (m5d-tap-lane-writes n)
    :in-theory (e/d (m5d-tap-lane-writes m5d-tap-actual-lane-updates m5d-tap-partinst-eval)
        (m5d-tap-wa m5d-tap-data m5d-tap-storage-var svex-eval svex-call 4vec-part-install))))))
(local (defthmd m5d-tap-select-eval
 (equal (svex-eval (svex-call '?* (list cond a b)) env) (4vec-?* (svex-eval cond env) (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd m5d-tap-complete-native-write-shape
 (equal (m5d-tap-next-mem) (m5d-tap-resolved-memory))
 :hints (("Goal" :in-theory (union-theories '((:e m5d-tap-next-mem) (:e m5d-tap-resolved-memory)) (theory 'minimal-theory))))))
(local (defthmd m5d-tap-compiled-memory-is-real-high
 (implies (bitp rx)
   (equal (svex-eval (m5d-tap-next-mem) (s14-public-native-base 1 rx prior))
          (m5d-tap-physical-ram (s14-public-native-high prior 1 rx))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name '("tape_ram" . "ram_MEM")) (rst 1)))
   :in-theory (union-theories '(m5d-tap-next-mem m5d-tap-limit-eval svex-rewrite-top-correct
          m5d-kv-specialization-respects-the-actual-native-parameter-environment m5d-tap-physical-ram m5d-tap-prior-ram
          m5d-tap-register-key (:e cons) (:e natp) (:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-tap-resolved-memory-value
 (equal (svex-eval (m5d-tap-resolved-memory) env)
     (4vec-concat 18432 (4vec-?* (svex-eval (m5d-tap-we) env)
        (m5d-tap-actual-lane-updates 9 env (svex-eval (m5d-tap-storage-var) env))
        (svex-eval (m5d-tap-storage-var) env)) 0))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-resolved-memory m5d-tap-limit-eval m5d-tap-select-eval
      m5d-tap-all-vendor-lanes (:e natp)) (theory 'minimal-theory))))))
(defthmd m5d-the-fitted-18432-bit-token-ram-advances-through-its-nine-native-write-lanes
 (let* ((env (s14-public-native-base 1 rx prior)) (old (m5d-tap-prior-ram prior)))
  (implies (bitp rx)
   (equal (m5d-tap-physical-ram (s14-public-native-high prior 1 rx))
          (4vec-concat 18432 (4vec-?* (svex-eval (m5d-tap-we) env) (m5d-tap-actual-lane-updates 9 env old) old) 0))))
 :hints (("Goal" :use (m5d-tap-compiled-memory-is-real-high m5d-tap-complete-native-write-shape
           (:instance m5d-tap-resolved-memory-value (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-tap-prior-ram m5d-tap-register-key m5d-tap-storage-var
     m5d-tap-env-variable m5d-kv-raw-previous-state-is-the-actual-delayed-register) (theory 'minimal-theory)) :do-not-induct t)))

(defun m5d-tap-bit-at (ptr mem)
 (4vec-concat 1 (4vec-part-select ptr 1 (4vec-concat 18432 mem (4vec-x))) 0))
(defun m5d-tap-sync-response (enable ptr mem q p)
 (4vec-concat 1 (4vec-?* enable (4vec-part-select ptr 1 (4vec-concat 18432 mem (4vec-x))) (4vec-rsh (nfix p) q)) 0))
(local (defthmd m5d-tap-eval-read-bit-expression
 (equal (svex-eval (svex-call 'partsel (list index 1 (svex-call 'concat (list 18432 mem (svex-quote (4vec-x)))))) env)
    (4vec-part-select (svex-eval index env) 1 (4vec-concat 18432 (svex-eval mem env) (4vec-x))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-tap-compiled-response-is-real-high
 (implies (and (natp p) (bitp rx))
  (equal (svex-eval (m5d-tap-response-bit-term p) (s14-public-native-base 1 rx prior))
         (m5d-tap-q-bit p (s14-public-native-high prior 1 rx))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name '("tape_ram" . "bp_reg_sync")) (rst 1)))
   :in-theory (union-theories '(m5d-tap-response-bit-term m5d-tap-q-bit m5d-tap-prior-q m5d-tap-register-key
      svex-rewrite-top-correct m5d-tap-limit-eval m5d-tap-rsh-eval m5d-kv-specialization-respects-the-actual-native-parameter-environment
        nfix (:e cons) (:e natp) (:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-tap-evaluate-old-q
 (implies (natp p)
  (equal (svex-eval (m5d-tap-old-response-bit p) (s14-public-native-base 1 rx prior))
         (4vec-rsh p (m5d-tap-prior-q prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-old-response-bit m5d-tap-response-var m5d-tap-prior-q m5d-tap-register-key
     svex-rewrite-top-correct m5d-tap-rsh-eval m5d-tap-env-variable m5d-kv-raw-previous-state-is-the-actual-delayed-register
       nfix natp (:e cons) (:e natp)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5d-token-tape-every-registered-response-bit-samples-the-real-prior-memory
 (let* ((env (s14-public-native-base 1 rx prior)) (ptr (svex-eval (m5d-tap-ra p) env))
        (en (m5d-kv-probe-bit "chip/service/tape_read_Z" prior rx)))
  (implies (and (natp p) (< p 9) (bitp rx))
    (equal (m5d-tap-q-bit p (s14-public-native-high prior 1 rx))
           (m5d-tap-sync-response en ptr (m5d-tap-prior-ram prior) (m5d-tap-prior-q prior) p))))
 :hints (("Goal" :use (m5d-tap-compiled-response-is-real-high m5d-all-nine-tape-response-registers-and-original-data-pins-are-physical)
   :in-theory (union-theories '(m5d-tap-resolved-response m5d-tap-eval-read-bit-expression m5d-tap-select-eval
    m5d-tap-limit-eval m5d-tap-evaluate-old-q m5d-tap-storage-var m5d-tap-register-key m5d-tap-prior-ram
    m5d-kv-probe-bit m5d-tap-env-variable m5d-kv-raw-previous-state-is-the-actual-delayed-register
    m5d-tap-sync-response natp nfix (:e natp)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-the-nine-original-tape-output-pins-are-the-prior-synchronous-result
 (implies (and (natp p) (< p 9))
   (equal (svex-env-lookup (m5d-tap-port-bit "tape_word" p) (m5d-kv-board-low prior rx)) (m5d-tap-q-bit p prior)))
 :hints (("Goal" :use (m5d-all-nine-tape-response-registers-and-original-data-pins-are-physical
             (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock (name (m5d-tap-port-bit "tape_word" p))))
   :in-theory (union-theories '(m5d-kv-board-low m5d-kv-probe-bit svex-rewrite-top-correct m5d-tap-limit-eval
          m5d-tap-evaluate-old-q m5d-tap-q-bit natp nfix (:e natp)) (theory 'minimal-theory)) :do-not-induct t)))

