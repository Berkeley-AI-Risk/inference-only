; Reconstruct each full registered word from the routed native per-bit ports.
; A read sees the original pre-edge memory, including arbitrary X/Z values.
(in-package "SV")

(include-book "native-scratch-read-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (defthm s14-scratch-bank-size-positive
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*))) (implies r (and (natp (cadddr r)) (posp (caddr r)))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e natp) (:e posp))
                          (theory 'minimal-theory))))))

(local (defthmd s14-scratch-physical-bit-limit-eval
 (implies (natp w) (equal (svex-eval (s14-public-limit-term w x) env) (4vec-concat w (svex-eval x env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-physical-bit-rsh-eval
 (implies (natp w) (equal (svex-eval (svex-call 'rsh (list w x)) env) (4vec-rsh w (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (encapsulate () (local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
 (defthmd s14-scratch-qualified-bit-offset-natp
 (implies (and (natp bit) (posp w)) (natp (if (eql w 4) bit (mod bit w)))) :hints (("Goal" :use ((:instance acl2::mod-type (x bit) (y w)) (:instance acl2::integerp-mod (m bit) (n w))) :in-theory (enable natp posp))))))

(local (defthmd s14-scratch-physical-output-pin-at
 (implies (and (s14-scratch-physical-contactsp pins) (natp i) (< i (len pins)))
          (svex-lookup (nth i pins) (cadr (s14-machine-tables))))
 :hints (("Goal" :induct (nth i pins) :in-theory (e/d (s14-scratch-physical-contactsp nth) (s14-machine-tables svex-lookup))))))

(local (defthmd s14-scratch-physical-output-row-at
 (let* ((r (assoc-eq bank rows)) (lane (s14-native-scratch-row bank)) (pins (nth 6 lane)))
  (implies (and (s14-scratch-public-output-rowsp rows) r)
   (and (equal (len pins) (cadddr r)) (s14-scratch-physical-contactsp pins)
        (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))))) 
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-public-output-rowsp assoc-equal)
 (s14-native-scratch-row s14-scratch-physical-contactsp s14-machine-tables svex-lookup nth))))))

(local (defthmd s14-scratch-read-qualified-public-contacts
 (let* ((lane (s14-native-scratch-row bank)) (pins (nth 6 lane)))
  (implies (s14-scratch-visible-bitp bank bit)
   (and (svex-lookup (nth bit pins) (cadr (s14-machine-tables)))
        (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))))) 
 :hints (("Goal" :use ((:instance s14-scratch-physical-output-row-at (rows acl2::*s14-scratch-layout*))
 (:instance s14-scratch-physical-output-pin-at (i bit) (pins (nth 6 (s14-native-scratch-row bank)))))
 :in-theory (union-theories '(s14-scratch-visible-bitp (:e s14-scratch-public-output-rowsp)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-contact-delivers-low-snapshot
 (implies (svex-lookup name (cadr (s14-machine-tables)))
  (equal (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior))
         (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
 :hints (("Goal" :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (rst 1))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (m5d-vg-contact name))))
 :in-theory (union-theories '(m5d-kv-pre-pin) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-memory-register (bank cell w plane physical)
 (svex-env-lookup (s14-public-register-key (s14-native-scratch-path bank cell (s14-native-scratch-cell-reg w plane))) physical))

(defun s14-scratch-response-register (bank w bit physical)
 (svex-env-lookup (s14-public-register-key (s14-scratch-read-target-path bank w bit)) physical))

(defun s14-scratch-address-plus-offset (base off)
 (if (zp off) base (4vec-concat 32 (4vec-plus base off) 0)))

(defun s14-scratch-selected-old-memory-bit (bank w bit base physical)
 (let* ((cell (floor (nfix bit) w)) (plane (if (eql w 4) (mod bit 4) 0)) (off (if (eql w 4) 0 (mod bit w))))
  (4vec-part-select (s14-scratch-address-plus-offset base off) 1
    (4vec-concat (s14-native-scratch-cell-limit w) (s14-scratch-memory-register bank cell w plane physical) (4vec-x)))))

(defun s14-scratch-read-bit-step (re stored old-q qoff)
 (4vec-concat 1 (4vec-?* re stored (if (zp qoff) old-q (4vec-rsh qoff old-q))) 0))

(local (defthmd s14-scratch-runtime-var (equal (svex-eval (svex-var var) env) (svex-env-lookup var env)) :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-scratch-runtime-mux
 (equal (svex-eval (svex-call '?* (list cond a b)) env) (4vec-?* (svex-eval cond env) (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-scratch-runtime-index-eval
 (implies (natp i) (equal (svex-eval (s14-native-scratch-write-index base i) env)
                   (s14-scratch-address-plus-offset (svex-eval base env) i)))
 :hints (("Goal" :in-theory (e/d (s14-native-scratch-write-index s14-native-scratch-sdp-addr-term
 s14-scratch-address-plus-offset s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val) (4vec-concat 4vec-plus))))))

(local (defthmd s14-scratch-runtime-old-raw
 (equal (svex-eval (s14-native-scratch-raw-old bank cell w plane) (s14-public-native-base 1 rx prior))
        (s14-scratch-memory-register bank cell w plane prior))
 :hints (("Goal" :in-theory (union-theories '(s14-native-scratch-raw-old s14-scratch-memory-register
 s14-scratch-runtime-var m5d-kv-raw-previous-state-is-the-actual-delayed-register) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-runtime-old-q
 (equal (svex-eval (svex-var (s14-public-register-key (s14-scratch-read-target-path bank w bit))) (s14-public-native-base 1 rx prior))
        (s14-scratch-response-register bank w bit prior))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-response-register s14-scratch-runtime-var
  m5d-kv-raw-previous-state-is-the-actual-delayed-register) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-runtime-part-eval
 (equal (svex-eval (svex-call 'partsel (list index 1 old)) env) (4vec-part-select (svex-eval index env) 1 (svex-eval old env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-scratch-runtime-concat-x
 (implies (natp w)
 (equal (svex-eval (svex-call 'concat (list w x (svex-quote (4vec-x)))) env)
        (4vec-concat w (svex-eval x env) (4vec-x))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-runtime-cell-limit-natp (natp (s14-native-scratch-cell-limit w))
 :hints (("Goal" :in-theory (enable s14-native-scratch-cell-limit)))))

(local (defthmd s14-scratch-runtime-step
 (let* ((env (s14-public-native-base 1 rx prior)) (qoff (if (eql w 4) bit (mod bit w)))
        (re (m5d-kv-probe-bit (nth 2 (s14-native-scratch-row bank)) prior rx)))
  (implies (and (natp bit) (posp w))
   (equal (svex-eval (s14-scratch-read-step-from-base bank w bit base) env)
    (s14-scratch-read-bit-step re (s14-scratch-selected-old-memory-bit bank w bit (svex-eval base env) prior)
          (s14-scratch-response-register bank w bit prior) qoff))))
 :hints (("Goal" :use (s14-scratch-qualified-bit-offset-natp)
  :in-theory (union-theories '(s14-scratch-read-step-from-base s14-scratch-selected-old-memory-bit s14-scratch-read-bit-step
   s14-scratch-physical-bit-limit-eval s14-scratch-physical-bit-rsh-eval s14-scratch-runtime-old-q s14-scratch-runtime-old-raw
   s14-scratch-runtime-mux s14-scratch-runtime-part-eval s14-scratch-runtime-concat-x
   s14-scratch-runtime-cell-limit-natp s14-scratch-runtime-index-eval m5d-kv-probe-bit svex-rewrite-top-correct (:e natp))
     (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-sampled-read-address (bank w prior rx)
 (svex-eval (s14-scratch-read-labelled-base bank w) (s14-public-native-base 1 rx prior)))

(defun s14-scratch-sampled-read-enable (bank prior rx)
 (b* (((mv & low) (s14-native-half-clock prior 0 1 rx nil))) (svex-env-lookup (nth 2 (s14-native-scratch-row bank)) low)))

(defun s14-scratch-visible-stored-bit (bank w bit base prior)
 (4vec-concat 1 (s14-scratch-selected-old-memory-bit bank w bit base prior) 0))

(local (defthmd s14-scratch-truly-conditional-read
 (implies (and (bitp re) (natp off))
  (equal (s14-scratch-read-bit-step re stored raw-q off)
       (if (equal re 1) (4vec-concat 1 stored 0) (4vec-concat 1 (4vec-rsh off raw-q) 0))))
 :hints (("Goal" :cases ((equal off 0)) :in-theory (enable s14-scratch-read-bit-step bitp 4vec-?* 3vec-?* 4vec-rsh 4vec-shift-core)))))

(defthmd s14-fitted-scratch-fetch-captures-the-requested-ordinary-bit-or-holds
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (en (s14-scratch-sampled-read-enable bank prior rx))
        (base (s14-scratch-sampled-read-address bank w prior rx)))
   (implies (and (s14-scratch-visible-bitp bank bit) (bitp rx) (bitp en))
    (equal (s14-scratch-registered-output-bit bank w bit (s14-public-native-high prior 1 rx))
     (if (equal en 1) (s14-scratch-visible-stored-bit bank w bit base prior)
                      (s14-scratch-registered-output-bit bank w bit prior)))))
 :hints (("Goal" :use (s14-every-native-registered-scratch-response-samples-the-labelled-physical-read-port
        s14-scratch-read-qualified-public-contacts
  (:instance s14-scratch-contact-delivers-low-snapshot (name (nth 2 (s14-native-scratch-row bank))))
  (:instance s14-scratch-runtime-step (base (s14-scratch-read-labelled-base bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
          (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (:instance s14-scratch-qualified-bit-offset-natp (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (:instance s14-scratch-truly-conditional-read (re (s14-scratch-sampled-read-enable bank prior rx))
   (stored (s14-scratch-selected-old-memory-bit bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit
               (s14-scratch-sampled-read-address bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) prior rx) prior))
   (raw-q (s14-scratch-response-register bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit prior))
   (off (if (eql (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) 4) bit (mod bit (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))))))
 :in-theory (union-theories '(s14-scratch-sampled-read-enable s14-scratch-sampled-read-address s14-scratch-visible-stored-bit
  s14-scratch-visible-bitp s14-scratch-response-register s14-scratch-registered-output-bit s14-scratch-bank-size-positive m5d-kv-probe-bit (:e posp) (:e natp))
   (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-visible-word (bank w n current-data base physical)
 (if (zp n) 0 (let ((i (1- n)))
  (4vec-concat i (s14-scratch-visible-word bank w i current-data base physical)
    (if current-data (s14-scratch-visible-stored-bit bank w i base physical)
                     (s14-scratch-registered-output-bit bank w i physical))))))

(local (defthmd s14-scratch-visible-word-fetch-law
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (en (s14-scratch-sampled-read-enable bank prior rx))
        (base (s14-scratch-sampled-read-address bank w prior rx)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp n)
                (<= n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))) (bitp rx) (bitp en))
   (equal (s14-scratch-visible-word bank w n nil 0 (s14-public-native-high prior 1 rx))
     (if (equal en 1) (s14-scratch-visible-word bank w n t base prior)
                      (s14-scratch-visible-word bank w n nil 0 prior)))))
 :hints (("Goal" :induct (s14-scratch-visible-word bank w n current-data base physical)
 :in-theory (e/d (s14-scratch-visible-word s14-scratch-visible-bitp)
   (s14-scratch-selected-old-memory-bit s14-scratch-visible-stored-bit s14-scratch-registered-output-bit
    s14-scratch-sampled-read-enable s14-scratch-sampled-read-address s14-public-native-high 4vec-concat)))
  ("Subgoal *1/2" :use ((:instance s14-fitted-scratch-fetch-captures-the-requested-ordinary-bit-or-holds (bit (1- n))))))))

(defthmd s14-every-fitted-scratch-registered-word-captures-the-addressed-prior-word-or-frames
 (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr row)) (bits (cadddr row))
        (en (s14-scratch-sampled-read-enable bank prior rx)) (base (s14-scratch-sampled-read-address bank w prior rx)))
  (implies (and row (bitp rx) (bitp en))
   (equal (s14-scratch-visible-word bank w bits nil 0 (s14-public-native-high prior 1 rx))
     (if (equal en 1) (s14-scratch-visible-word bank w bits t base prior)
                      (s14-scratch-visible-word bank w bits nil 0 prior)))))
 :hints (("Goal" :use ((:instance s14-scratch-visible-word-fetch-law (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
 :in-theory (union-theories '(s14-scratch-bank-size-positive) (theory 'minimal-theory)) :do-not-induct t)))
