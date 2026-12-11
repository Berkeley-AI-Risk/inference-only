(in-package "SV")
(include-book "fit03-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-seed-fields* '("seed_lo" "seed_hi" "state_lo" "state_hi"))

(defun s03-delay-keys (names)
  (if (endp names) nil
    (cons (make-svar :name (car names) :delay 1) (s03-delay-keys (cdr names)))))

(defun s03-output-keys (names)
  (if (endp names) nil
    (cons (make-svar :name (car names)) (s03-output-keys (cdr names)))))

(defun s03-lookup-equations (keys equations)
  (if (endp keys) nil
    (cons (svex-lookup (car keys) equations) (s03-lookup-equations (cdr keys) equations))))

(defconst *s03-low-clock* '(("clk" . 0)))

; SVEX records one-step delays for the sampler's combinational wires too.
; Feed the extracted low-phase equations into the rising phase. This derives
; the delayed values of live, done and the other controls from the same inputs.
(defconst *s03-low-sampler-equations*
  (with-fast-alist *s03-low-clock*
    (svex-alist-compose (cadr *s03-source-sampler-tables*) *s03-low-clock*)))

(defconst *s03-rising-state-substitution*
  (acons "clk" 1 *s03-low-sampler-equations*))

(defun s03-compose-sampler-fields (keys equations substitution)
  (with-fast-alist substitution
    (let ((selected (s03-lookup-equations keys equations)))
      (svexlist-rewrite-top (svexlist-compose selected substitution)))))

(defun s03-sampler-rising-equations (names)
  (s03-compose-sampler-fields (s03-delay-keys names)
                             (cadr *s03-source-sampler-tables*)
                             *s03-rising-state-substitution*))

(defun s03-sampler-pre-equations (names)
  (s03-compose-sampler-fields (s03-output-keys names)
                             (car *s03-source-sampler-tables*)
                             *s03-low-clock*))

(defconst *s03-seed-keys* (s03-delay-keys *s03-seed-fields*))
(defconst *s03-seed-equations*
  (s03-sampler-rising-equations *s03-seed-fields*))

(assert-event (not (member-equal nil *s03-seed-equations*)))

(defun s03-sampler-seed-state (regs)
  (list (svex-env-lookup (car *s03-seed-keys*) regs)
        (svex-env-lookup (cadr *s03-seed-keys*) regs)
        (svex-env-lookup (caddr *s03-seed-keys*) regs)
        (svex-env-lookup (cadddr *s03-seed-keys*) regs)))

(defun s03-seed-rising-env (rst clear seed-write seed phase row seeds)
  (append (list (cons "rst_n" rst) (cons "clear" clear) (cons "seed_write" seed-write)
                (cons "seed_in" seed)
                (s14-old-pin "phase" phase) (s14-old-pin "row" row))
          (pairlis$ *s03-seed-keys* seeds)))

; Prove that the selected equations really are a projection of the full
; sampler's extracted next-state alist.
(defthmd s03-seed-equations-project-source-state
  (equal (s03-sampler-seed-state
          (svex-alist-eval (cadr *s03-source-sampler-tables*) env))
         (svexlist-eval
          (s03-lookup-equations *s03-seed-keys* (cadr *s03-source-sampler-tables*)) env))
  :hints (("Goal" :in-theory (enable s03-sampler-seed-state))))

(fgl::def-fgl-thm stories260k-fit03-sampler-seeds-follow-the-reference-on-a-rise
  (implies (and (bitp rst) (bitp clear) (bitp seed-write)
                (unsigned-byte-p 128 seed) (unsigned-byte-p 4 phase)
                (unsigned-byte-p 9 row)
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi))
    (let* ((seeds (list seed-lo seed-hi state-lo state-hi))
           (env (s03-seed-rising-env rst clear seed-write seed phase row seeds))
           (value (svexlist-eval *s03-seed-equations* env)))
      (cond ((equal rst 0) (equal value '(1 0 1 0)))
            ((equal clear 1) (equal value (list seed-lo seed-hi seed-lo seed-hi)))
            ((equal seed-write 1)
             (let ((initial (acl2::ts-initial seed)))
               (equal value (list (car initial) (cadr initial) (car initial) (cadr initial)))))
            ((and (equal phase 9) (equal row 511))
             (let ((advance (acl2::ts-advance (list state-lo state-hi))))
               (equal value (list seed-lo seed-hi (car advance) (cadr advance)))))
            (t (equal value seeds)))))
  :rule-classes nil)
