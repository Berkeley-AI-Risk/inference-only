; Check the fitted PROM response, saved W10 bank, and arithmetic mux on real clocks.
(in-package "SV")

(include-book "native-special-fetch-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))

(defun s14-special-rom-lane (role bank)
  (if (eq role :weights) (s14-fetch-weight-lane bank) (s14-fetch-rotary-lane)))

(defun s14-special-rom-request (role bank)
  (if (eq role :weights) (s14-fetch-weight-request-term bank) (s14-fetch-rotary-request-term)))

(defun s14-special-rom-operand (role)
  (s14-arithmetic-source-word (if (eq role :weights) "weights" "rotary")))

(defconst *s14-special-weight-holder-fields*
  '((nil ("core" . "weight_rom_ADAREG_G[14]_2") 1)
    (nil ("core" . "weight_rom_ADAREG_G[15]_2") 1)
    (nil ("core" . "weight_rom_ADAREG_G[16]_2") 1)
    (nil ("core" . "weight_rom_ADAREG_G[17]_2") 1)))

(defun s14-special-weight-holder-bits (fields)
  (if (endp fields) 0
    (svex-call 'concat (list 1 (s14-public-previous-term (car fields))
                           (s14-special-weight-holder-bits (cdr fields))))))

(defund s14-special-weight-holder ()
  (s14-special-weight-holder-bits *s14-special-weight-holder-fields*))

(defun s14-special-weight-disabled-terms (count)
  (if (zp count) nil
    (cons (s14-arithmetic-case-equal (s14-special-rom-request :weights (1- count)) 0)
          (s14-special-weight-disabled-terms (1- count)))))

(defund s14-special-weight-no-requests ()
  (s14-arithmetic-and (s14-special-weight-disabled-terms 16)))

(defun s14-special-rom-check-inputs (kind role bank)
  (let* ((lane (s14-special-rom-lane role bank))
         (pre (s14-special-fetch-pre-word lane))
         (post (s14-special-fetch-post-word lane))
         (req (s14-special-rom-request role bank)))
    (case kind
      (:capture (list (s14-arithmetic-case-equal req 1)
                      (s14-arithmetic-known-word post)))
      (:frame (list (s14-arithmetic-case-equal req 0)
                    (s14-arithmetic-known-word pre)))
      (:mux (cons (s14-arithmetic-known-word pre)
                  (and (eq role :weights)
                       (list (s14-arithmetic-case-equal (s14-special-weight-holder) bank)))))
      (:select (list (s14-arithmetic-case-equal req 1)))
      (:save (list (s14-special-weight-no-requests)))
      (otherwise nil))))

(defun s14-special-rom-check-terms (kind role bank)
  (let* ((lane (s14-special-rom-lane role bank))
         (pre (s14-special-fetch-pre-word lane)))
    (case kind
      (:capture (list (s14-special-fetch-risen-state-term pre)
                      (s14-special-fetch-post-word lane)))
      (:frame (list (s14-special-fetch-risen-state-term pre) pre))
      (:mux (list (s14-special-rom-operand role) pre))
      (:select (list (s14-special-fetch-risen-state-term (s14-special-weight-holder)) bank))
      (:save (list (s14-special-fetch-risen-state-term (s14-special-weight-holder))
                   (s14-special-weight-holder)))
      (otherwise (list 0 0)))))

(defund s14-special-rom-contact-miter (kind role bank)
  (let ((pair (s14-special-rom-check-terms kind role bank)))
    (s14-effect-when-equal (s14-arithmetic-and (s14-special-rom-check-inputs kind role bank)) 1
      (s14-public-bit-difference (car pair) (cadr pair)) 0)))

(local (acl2::memoize 's14-special-fetch-pre-word :ideal-okp t))
(local (acl2::memoize 's14-special-fetch-post-word :ideal-okp t))
(local (acl2::memoize 's14-special-fetch-risen-state-term :ideal-okp t))
(local (acl2::memoize 's14-special-rom-contact-miter :ideal-okp t))

(local
 (defthmd s14-special-rom-check-no-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
     :in-theory (enable svex-env-check-boolmasks)))))

(local
 (defun s14-special-rom-miter-proof-event (kind role bank name)
   (declare (xargs :mode :program))
   (b* ((term (s14-special-rom-contact-miter kind role bank))
          (- (cw "Checking fit14 special ROM contact ~x0, ~x1, bank ~x2~%" kind role bank))
          (proof (s14-public-proof-for-difference term nil)))
     `(defthmd ,name
        (equal (svex-eval (s14-special-rom-contact-miter ,kind ,role ,bank) env) 0)
        :hints (("Goal"
          :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                  (term (s14-special-rom-contact-miter ,kind ,role ,bank))
                  (bools nil) (proof ',proof)))
          :in-theory (union-theories '(s14-special-rom-check-no-masks
                (:e s14-special-rom-contact-miter) (:e svar-boolmasks-p)
                (:e s14-snapshot-verified-proof))
             (theory 'minimal-theory))
          :do-not-induct t))))))

(local
 (defun s14-special-weight-checked-contact-name (kind bank)
   (acl2::packn-pos (list 's14-fitted-weight- kind '- bank) 's14-special-weight-holder)))

(local
 (defun s14-special-weight-proven-prefix-name (kind count)
   (acl2::packn-pos (list 's14-fitted-weight- kind '-below- count) 's14-special-weight-holder)))

(local
 (defun s14-special-weight-contact-proofs (kind count)
   (declare (xargs :mode :program))
   (if (zp count) nil
     (let* ((bank (1- count))
            (single (s14-special-weight-checked-contact-name kind bank))
            (prefix (s14-special-weight-proven-prefix-name kind count))
            (earlier (s14-special-weight-proven-prefix-name kind bank)))
       (append (s14-special-weight-contact-proofs kind bank)
         (list (list 'local (s14-special-rom-miter-proof-event kind :weights bank single))
           (list 'local
             `(defthmd ,prefix
                (implies (and (natp bank) (< bank ,count))
                  (equal (svex-eval (s14-special-rom-contact-miter ,kind :weights bank) env) 0))
                :hints (("Goal" :cases ((equal bank ,bank))
                  :use ,(if (zp bank) (list single) (list single earlier))
                  :in-theory (union-theories '(natp (:e equal) (:e <)) (theory 'minimal-theory))
                  :do-not-induct t))))))))))

(make-event (list 'local (s14-special-rom-miter-proof-event :capture :rotary 0 's14-fitted-rotary-capture)))
(make-event (list 'local (s14-special-rom-miter-proof-event :frame :rotary 0 's14-fitted-rotary-frame)))
(make-event (list 'local (s14-special-rom-miter-proof-event :mux :rotary 0 's14-fitted-rotary-mux)))

(defthmd s14-fitted-rotary-capture-frame-and-intake-mux-are-checked
  (implies (member-eq kind '(:capture :frame :mux))
    (equal (svex-eval (s14-special-rom-contact-miter kind :rotary 0) env) 0))
  :hints (("Goal"
    :use (s14-fitted-rotary-capture s14-fitted-rotary-frame s14-fitted-rotary-mux)
    :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))

(make-event (cons 'progn (s14-special-weight-contact-proofs :capture 16)))
(make-event (cons 'progn (s14-special-weight-contact-proofs :frame 16)))
(make-event (cons 'progn (s14-special-weight-contact-proofs :mux 16)))
(make-event (cons 'progn (s14-special-weight-contact-proofs :select 16)))
(make-event (list 'local (s14-special-rom-miter-proof-event :save :weights 0 's14-fitted-weight-save)))

(defthmd s14-fitted-w10-capture-frame-mux-and-holder-are-checked
  (implies (and (natp bank) (< bank 16)
                (member-eq kind '(:capture :frame :mux :select)))
    (equal (svex-eval (s14-special-rom-contact-miter kind :weights bank) env) 0))
  :hints (("Goal"
    :use (s14-fitted-weight-capture-below-16 s14-fitted-weight-frame-below-16
          s14-fitted-weight-mux-below-16 s14-fitted-weight-select-below-16)
    :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-fitted-weight-holder-frames-with-the-real-requests-off
  (equal (svex-eval (s14-special-rom-contact-miter :save :weights 0) env) 0)
  :hints (("Goal" :use s14-fitted-weight-save :in-theory (theory 'minimal-theory))))
