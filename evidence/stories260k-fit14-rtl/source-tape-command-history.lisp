(in-package "SV")

(include-book "source-tape-readback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-command-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s260-saved-tape (prior fixed)
  (s260-pin '("tape_ram" . "ram_MEM") (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 1 fixed))))
(defthmd s260-single-tape-path
 (equal (s260-port-values '(("tape_ram" . "ram_MEM")) sample) (list (s260-pin '("tape_ram" . "ram_MEM") sample)))
 :hints (("Goal" :in-theory (enable s260-pin s260-port-values))))
(defthmd s260-tape-state-carried-between-rises
 (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)))
   (and (equal (s260-saved-tape next fixed) (s260-pin '("tape_ram" . "ram_MEM") post))
        (implies (equal (car pins) 1) (equal (s260-pin '("tape_ram" . "ram_MEM") pre) (s260-saved-tape prior fixed)))))
 :hints (("Goal" :use ((:instance s260-register-carry-denotes (paths '(("tape_ram" . "ram_MEM"))) (table (s260-instrumented-ports))
                   (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
                   (before (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
             (:instance s260-registers-ignore-serial-denotes (paths '(("tape_ram" . "ram_MEM"))) (table (s260-instrumented-ports))
                   (before prior) (rx (cadr pins))))
         :in-theory (union-theories '(s260-saved-tape s260-single-tape-path s260-instrumented-rise
               (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p) (:e s260-instrumented-ports) (:e s260-machine)
               (:e car) mv-nth (:e zp) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))
(defthmd s260-tape-di-data-field
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
   (equal (s260-pin '("tape_ram" . "DI") pre) (4vec-concat 9 (s260-pin "tape_write_data" pre) 0)))
 :hints (("Goal" :use ((:instance s260-instrumented-combinational-ports (outputs '(("tape_ram" . "DI")))
                      (inputs '("tape_write_data")) (locals '("d")) (exprs '((concat 9 "d" 0)))))
         :in-theory (e/d (s260-port-values s260-pin svexlist-eval svex-eval svex-apply svex-env-lookup)
                         (4vec-concat s260-instrumented-rise s260-projected-circuit-okp s260-instrumented-ports)))))

(defthmd s260-parked-physical-write-pins
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (s260-binding-agrees-p (s260-parked-bits) prior) (s260-parked-table-inputs-p pre))
     (and (equal (s260-pin '("tape_ram" . "CEA") pre) (s260-pin "append_ok" pre))
          (equal (s260-pin '("tape_ram" . "DI") pre) (s260-command-tape-word pre)))))
 :hints (("Goal" :use (s260-parked-table-ports s260-parked-work-is-silent s260-parked-released-reset-pin
          (:instance s260-parked-work-port-zero (path "done") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
          (:instance s260-parked-tape-decoded (app (s260-pin "append_ok" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
            (length (s260-pin "length" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
            (low (s260-pin "low_byte" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
            (high (s260-pin "high_byte" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
            (winner (s260-pin "winner" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
          )
       :in-theory (union-theories '(s260-parked-table-inputs-p s260-command-tape-word s260-parked-tape-fields
                s260-bit-pins-are-four-state (:e s260-parked-work-port-p) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-tape-after-command (s)
 (let ((tape (acl2::tp-get :tape s)) (a (s260-nonrunning-actions s)))
   (cond ((equal (nth 2 a) 1) nil) ((equal (car a) 1) (append tape (list (acl2::tp-token (s260-nonrunning-frame s))))) (t tape))))
(defthmd s260-reference-command-tape-update
 (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)) (a (s260-nonrunning-actions s)))
    (implies (and (not (acl2::tp-get :plan s)) (s260-legal-frame-kind (s260-nonrunning-frame s)) (eql (nth 1 a) 0))
      (equal (acl2::tp-get :tape next) (s260-tape-after-command s))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s260-tape-word-after-a-released-command
 (b* ((fixed (s260-source-configuration)) (pins (list 1 rx)) ((mv next & &) (s260-instrumented-rise prior pins fixed))
      (old (s260-physical-tape-word probe (s260-saved-tape prior fixed))) (a (s260-nonrunning-actions s)))
   (implies (and (bitp rx) (unsigned-byte-p 11 probe) (s260-command-invariant prior fixed s g))
      (equal (s260-physical-tape-word probe (s260-saved-tape next fixed))
        (if (and (eql (car a) 1) (equal probe (len (acl2::tp-get :tape s)))) (acl2::tp-token (s260-nonrunning-frame s)) old))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
   :use ((:instance s260-tape-state-carried-between-rises (pins (list 1 rx)) (fixed (s260-source-configuration)))
         (:instance s260-tape-di-data-field (pins (list 1 rx)) (fixed (s260-source-configuration)))
         (:instance s260-parked-physical-write-pins (fixed (s260-source-configuration)))
         (:instance s260-parked-physical-command (fixed (s260-source-configuration)))
         (:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read (pins (list 1 rx)))
         s260-command-bounds-and-enables)
   :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) s260-command-invariant s260-parked-table-inputs-p
             car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-known-tape-word-p (probe prior s)
 (let ((tape (acl2::tp-get :tape s)))
   (implies (< (nfix probe) (len tape))
     (equal (s260-physical-tape-word probe (s260-saved-tape prior (s260-source-configuration))) (nth probe tape)))))
(defthmd s260-nth-tape-with-appended-token
 (implies (natp i)
   (equal (nth i (append tape (list tok))) (cond ((< i (len tape)) (nth i tape)) ((equal i (len tape)) tok) (t nil))))
 :hints (("Goal" :induct (nth i tape) :in-theory (enable nth))))
(defthmd s260-released-command-carries-known-word
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
      ((mv next & &) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (unsigned-byte-p 11 probe) (bitp rx) (s260-command-invariant prior fixed s g)
              (s260-known-tape-word-p probe prior s) (eql (nth 1 (s260-nonrunning-actions s)) 0))
       (s260-known-tape-word-p probe next ref)))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
     :use (s260-tape-word-after-a-released-command s260-reference-command-tape-update
           (:instance s260-sampled-command-from-invariant (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-known-tape-word-p s260-tape-after-command s260-nth-tape-with-appended-token
                    s260-command-invariant s260-append-length-and-shape unsigned-byte-p integer-range-p natp nfix
                    (:type-prescription len) (:e len) (:e expt) (:e eql) car-cons cdr-cons)
                         (theory 'minimal-theory)))))

(defthmd s260-every-reset-clears-logical-tape
 (s260-known-tape-word-p probe prior (acl2::tp-reset))
 :hints (("Goal" :in-theory (enable s260-known-tape-word-p))))
(defthmd s260-command-carries-known-word-on-binary-pins
 (b* ((fixed (s260-source-configuration)) ((mv next & &) (s260-instrumented-rise prior p fixed))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (unsigned-byte-p 11 probe) (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
        (s260-command-invariant prior fixed s g) (s260-known-tape-word-p probe prior s)
        (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
        (s260-known-tape-word-p probe next ref)))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
                    (:instance s260-released-command-carries-known-word (rx (cadr p)))
                    (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
    :in-theory (union-theories '(s260-every-reset-clears-logical-tape mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s260-state-after-pins (pins prior fixed)
 (if (endp pins) prior
   (b* (((mv next & &) (s260-instrumented-rise prior (car pins) fixed)))
      (s260-state-after-pins (cdr pins) next fixed))))
(defun s260-reference-after-pins (pins edge rom s)
 (if (endp pins) s
   (b* (((mv ref & &) (acl2::tp-cycle (car pins) edge rom s)))
      (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom ref))))
(defthmd s260-state-after-commands-preserves-tape
 (implies (and (equal fixed (s260-source-configuration)) (unsigned-byte-p 11 probe) (acl2::tp-pins-p pins)
           (s260-before-accepted-step-p pins edge rom s) (s260-command-invariant prior fixed s g)
           (s260-known-tape-word-p probe prior s))
   (s260-known-tape-word-p probe (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
        :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-state-after-pins
             s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)))
                   (:instance s260-command-carries-known-word-on-binary-pins (p (car pins))))
          :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (:free (f) (s260-state-after-pins pins prior f))
                (s260-reference-after-pins pins edge rom s))
          :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-all-appended-tokens-remain-at-their-physical-addresses-before-first-step
 (b* ((fixed (s260-source-configuration)) (reference (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (tape (acl2::tp-get :tape reference))
      (actual (s260-state-after-pins (cons '(0 1) history) (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (unsigned-byte-p 11 probe) (< probe (len tape)))
      (equal (s260-physical-tape-word probe (s260-saved-tape actual fixed)) (nth probe tape))))
 :hints (("Goal" :use ((:instance s260-state-after-commands-preserves-tape (pins history) (edge 1) (s (acl2::tp-reset))
        (fixed (s260-source-configuration)) (g nil) (prior (mv-nth 0 (s260-instrumented-rise
             (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) '(0 1) (s260-source-configuration)))))
        (:instance s260-reset-command-invariant (rx 1) (fixed (s260-source-configuration))
             (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))))
      :expand ((:free (prior fixed) (s260-state-after-pins (cons '(0 1) history) prior fixed)))
      :in-theory (union-theories '(s260-known-tape-word-p unsigned-byte-p integer-range-p nfix natp (:e expt)
           (:e bitp) (:e acl2::tp-reset) (:e acl2::tp-get) (:e len) endp atom car-cons cdr-cons) (theory 'minimal-theory))))
 :rule-classes nil)
