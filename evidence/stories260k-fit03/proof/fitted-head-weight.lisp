(in-package "SV")
(include-book "fitted-head-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fixed-storage" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-head-weight-plane-path (bank plane)
  (list* "core" (concatenate 'string "weight_rom_weight_rom_" (str::natstr bank)
                             "_" (str::natstr plane) "_s")
         "bp_reg_sync"))

(defun ts-head-weight-selector-path (bit)
  (cons "core" (concatenate 'string "weight_rom_ADAREG_G[" (str::natstr (+ 14 (nfix bit))) "]_2")))

(defun ts-head-weight-plane-next (bank plane)
  (ts-row-fitted-state-form (ts-head-weight-plane-path bank plane)))

(defun ts-head-weight-choice (bank plane)
  ;; The elaborated state equation is concat32(concat1(mux, old >> 1), 0).
  (cadr (svex-call->args (cadr (svex-call->args (ts-head-weight-plane-next bank plane))))))

(defun ts-head-weight-read-enable (bank)
  (car (svex-call->args (ts-head-weight-choice bank 0))))

(defun ts-head-weight-read-address ()
  (car (svex-call->args (cadr (svex-call->args (ts-head-weight-choice 0 0))))))

(defun ts-head-weight-old (path)
  (svex-var (s14-public-register-key path)))

(defun ts-head-weight-plane-reference (bank plane image)
  (let ((old (ts-head-weight-old (ts-head-weight-plane-path bank plane))))
    (svex-call 'concat
       (list 32 (svex-call 'concat
                  (list 1 (svex-call '?* (list (ts-head-weight-read-enable bank)
                                              (svex-call 'partsel
                                                 (list (ts-head-weight-read-address) 1 (svex-quote image)))
                                              old))
                          (svex-call 'rsh (list 1 old)))) 0))))

(defun ts-head-weight-plane-p (bank plane)
  (let* ((select (cadr (svex-call->args (ts-head-weight-choice bank plane))))
         (literal (caddr (svex-call->args select)))
         (image (svex-quote->val literal))
         (expected (nth plane (nth bank *s14-native-w10*))))
    (and (equal (svex-kind literal) :quote)
         (equal (loghead 16384 (4vec->upper image)) expected)
         (equal (loghead 16384 (4vec->lower image)) expected)
         (equal (ts-head-weight-plane-next bank plane)
                (ts-head-weight-plane-reference bank plane image)))))

(defun ts-head-weight-check-planes (count)
  (if (zp count) t
    (let ((index (1- count)))
      (and (ts-head-weight-plane-p (floor index 10) (mod index 10))
           (ts-head-weight-check-planes index)))))

(assert-event (ts-head-weight-check-planes 160))

(defun ts-head-weight-age-zero ()
  (svex-call '=== (list (ts-head-clock-field :age) 0)))

(defun ts-head-weight-gated-address ()
  (svex-call '?* (list (ts-head-weight-age-zero) (ts-head-weight-read-address) 0)))

(defun ts-head-weight-row-bank ()
  (svex-call 'partsel (list 8 1 (ts-head-clock-field :row))))

(defun ts-head-weight-reference-address ()
  (svex-call '?* (list (ts-head-weight-age-zero)
                       (svex-call 'concat
                         (list 6 (ts-head-clock-field :column)
                                 (s14-public-limit-term 8 (ts-head-clock-field :row))))
                       0)))

(defun ts-head-weight-enable-list (count bank)
  (if (zp count) nil
    (cons (ts-head-weight-read-enable bank) (ts-head-weight-enable-list (1- count) (1+ bank)))))

(defun ts-head-weight-port-enables ()
  (ts-row-pack-bits (ts-head-weight-enable-list 16 0)))

(defun ts-head-weight-reference-enables ()
  (svex-call '?* (list (ts-head-weight-age-zero)
                       (svex-call '?* (list (ts-head-weight-row-bank) 2 1))
                       0)))

(defun ts-head-weight-selector-bits (count bit next)
  (if (zp count) nil
    (let ((path (ts-head-weight-selector-path bit)))
      (cons (if next (ts-row-fitted-state-form path) (ts-head-weight-old path))
            (ts-head-weight-selector-bits (1- count) (1+ bit) next)))))

(defun ts-head-weight-selector (next)
  (ts-row-pack-bits (ts-head-weight-selector-bits 4 0 next)))

(defun ts-head-weight-reference-selector ()
  (svex-call '?* (list (ts-head-weight-age-zero) (ts-head-weight-row-bank)
                       (ts-head-weight-selector nil))))

(ts-head-clock-check (ts-head-weight-gated-address)
                     (ts-head-weight-reference-address)
                     ts-head-weight-age-zero-uses-the-tied-embedding-offset)

(ts-head-clock-check (ts-head-weight-port-enables)
                     (ts-head-weight-reference-enables)
                     ts-head-weight-enables-only-the-selected-embedding-bank)

(ts-head-clock-check (ts-head-weight-selector t)
                     (ts-head-weight-reference-selector)
                     ts-head-weight-bank-register-captures-and-holds-the-selection)

(defun ts-head-weight-bank-bits (count bank plane)
  (if (zp count) nil
    (cons (ts-head-weight-old (ts-head-weight-plane-path bank plane))
          (ts-head-weight-bank-bits (1- count) bank (1+ plane)))))

(defun ts-head-weight-bank-word (bank)
  (ts-row-pack-bits (ts-head-weight-bank-bits 10 bank 0)))

(defun ts-head-weight-when-selected (bank form)
  (svex-call '?*
             (list (svex-call 'bitand
                              (list (svex-call '=== (list (ts-head-weight-selector nil) bank))
                                    (ts-head-clock-sized 10 (ts-head-weight-bank-word bank))))
                   form 0)))

(defun ts-head-weight-selected-multiplier-word (bank)
  (ts-head-weight-when-selected bank (ts-head-arithmetic-field :weight)))

(defun ts-head-weight-selected-bank-word (bank)
  (ts-head-weight-when-selected bank (ts-head-weight-bank-word bank)))

(ts-head-clock-check (ts-head-weight-selected-multiplier-word 0)
                     (ts-head-weight-selected-bank-word 0)
                     ts-head-weight-bank-zero-supplies-the-multiplier)

(ts-head-clock-check (ts-head-weight-selected-multiplier-word 1)
                     (ts-head-weight-selected-bank-word 1)
                     ts-head-weight-bank-one-supplies-the-multiplier)

(defthmd ts-head-weight-multiplier-retains-the-selected-physical-word
  (implies (and (ts-head-clock-live-mac-p env)
                (member-equal bank '(0 1))
                (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word bank) env))
                (equal (svex-eval (ts-head-weight-selector nil) env) bank))
           (equal (svex-eval (ts-head-arithmetic-field :weight) env)
                  (svex-eval (ts-head-weight-bank-word bank) env)))
  :hints (("Goal" :cases ((equal bank 0))
           :use ((:instance ts-head-weight-bank-zero-supplies-the-multiplier)
                 (:instance ts-head-weight-bank-one-supplies-the-multiplier)
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 10) (form (ts-head-weight-bank-word bank))))
           :in-theory (union-theories '(ts-head-weight-selected-multiplier-word
                                        ts-head-weight-selected-bank-word ts-head-weight-when-selected
                                        ts-head-clock-sized ts-head-clock-eval-boolean-and
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                        member-equal (:e member-equal) (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
