(in-package "SV")
(include-book "fitted-row-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "exp-binding" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-probability-path (bank field)
  (list* "sampler" (concatenate 'string "exp_rom_exp_rom_0_" (str::natstr bank) "_s") field))

(defun ts-probability-image (bank)
  (svex-env-lookup (make-svar :name (ts-probability-path bank "ram_MEM"))
                   (caddr (ts-machine-tables))))

(defun ts-probability-contact-name (bank port bit)
  (concatenate 'string "probability_rom_" (str::natstr bank) "_" port
               (if (natp bit) (concatenate 'string "[" (str::natstr bit) "]") "")))

(defun ts-probability-contact (bank port bit)
  (ts-row-pre-contact-term (ts-probability-contact-name bank port bit)))

(defun ts-probability-address-bits (left bank bit)
  (if (zp left) nil
    (cons (ts-probability-contact bank "AD" bit)
          (ts-probability-address-bits (1- left) bank (1+ bit)))))

(defun ts-probability-address-form (bank)
  (ts-row-pack-bits (ts-probability-address-bits 12 bank 0)))

(defun ts-probability-payload-bits (left bit base ce reset image old)
  (if (zp left) 0
    (let* ((at (ts-row-bit-address base bit))
           (new (svex-call 'partsel (list at 1 image)))
           (prev (if (zp bit) old (svex-call 'rsh (list bit old))))
           (keep-or-load (svex-call '?* (list ce new prev)))
           (value (svex-call '?* (list reset 0 keep-or-load))))
      (svex-call 'concat (list 1 value
                              (ts-probability-payload-bits (1- left) (1+ bit) base ce reset image old))))))

(defun ts-probability-bank-expected (bank)
  (let* ((base (svex-call 'concat (list 2 0 (ts-probability-address-form bank))))
         (ce (ts-probability-contact bank "CE" nil))
         (reset (ts-probability-contact bank "RESET" nil))
         (image (svex-quote (4vec-concat 16384 (ts-probability-image bank) (4vec-x))))
         (old (svex-var (s14-public-register-key (ts-probability-path bank "bp_reg_sync"))))
         (low (ts-probability-payload-bits 4 0 base ce reset image old))
         (high (svex-call '?* (list reset 0 (svex-call 'rsh (list 4 old))))))
    (svex-rewrite-top (svex-call 'concat (list 32 (svex-call 'concat (list 4 low high)) 0)))))

(defun ts-probability-bank-actual (bank)
  (ts-row-fitted-state-form (ts-probability-path bank "bp_reg_sync")))

; The image is shared with the fit14 reference. Only the small address and
; control differences need solver proofs, so the table never enters SAT.
(defun ts-prove-probability-bank (bank name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-probability-bank-actual bank))
       (rhs (ts-probability-bank-expected bank))
       (leaves (ts-row-form-leaves 50 lhs rhs))
       (- (cw "Checking fitted probability-ROM bank ~x0 with ~x1 leaf comparisons.~%" bank (len leaves)))
       (proofs (ts-row-form-leaf-certificates leaves)))
    (value
     `(defthmd ,name
        (equal (svex-eval (ts-probability-bank-actual ,bank) env)
               (svex-eval (ts-probability-bank-expected ,bank) env))
        :hints (("Goal"
                 :use ((:instance ts-row-form-certificates-entail-edge-equivalence
                                  (fuel 50) (a (ts-probability-bank-actual ,bank))
                                  (b (ts-probability-bank-expected ,bank)) (proofs ',proofs)))
                 :in-theory (union-theories '((:e ts-probability-bank-actual)
                                              (:e ts-probability-bank-expected)
                                              (:e ts-row-form-leaves)
                                              (:e ts-row-form-leaf-certificates-ok))
                                            (theory 'minimal-theory))
                 :do-not-induct t))))))

(make-event (ts-prove-probability-bank 0 'ts-probability-fitted-bank-0-edge state))
(make-event (ts-prove-probability-bank 1 'ts-probability-fitted-bank-1-edge state))
(make-event (ts-prove-probability-bank 2 'ts-probability-fitted-bank-2-edge state))
(make-event (ts-prove-probability-bank 3 'ts-probability-fitted-bank-3-edge state))
(make-event (ts-prove-probability-bank 4 'ts-probability-fitted-bank-4-edge state))
(make-event (ts-prove-probability-bank 5 'ts-probability-fitted-bank-5-edge state))
(make-event (ts-prove-probability-bank 6 'ts-probability-fitted-bank-6-edge state))
(make-event (ts-prove-probability-bank 7 'ts-probability-fitted-bank-7-edge state))

(defun ts-probability-images (bank n)
  (if (zp n) nil
    (cons (ts-probability-image bank) (ts-probability-images (1+ (nfix bank)) (1- n)))))

(defconst *ts-probability-images* (ts-probability-images 0 8))

(assert-event (equal *ts-probability-images* *s14-exp-prom-images*))

(defund ts-probability-table-read (index)
  (s14-prom-plane-lookup 4 index *ts-probability-images*))

(defthmd ts-probability-table-read-is-trained-word
  (implies (unsigned-byte-p 12 index)
           (equal (ts-probability-table-read index) (nth index (exp-words))))
  :hints (("Goal" :use ((:instance s14-exp-physical-member (n 4096) (i index)))
           :in-theory (e/d (ts-probability-table-read s14-exp-physical-wordp unsigned-byte-p integer-range-p)
                           (s14-exp-physical-words s14-prom-plane-lookup exp-words (:e exp-words)))
           :do-not-induct t)))

(defun ts-probability-bank-inputs (bank)
  (list (ts-probability-contact bank "CE" nil)
        (ts-probability-contact bank "RESET" nil)
        (ts-probability-address-form bank)))

(defthmd ts-probability-rom-banks-have-the-same-inputs
  (implies (unsigned-byte-p 3 bank)
           (equal (ts-probability-bank-inputs bank) (ts-probability-bank-inputs 0)))
  :hints (("Goal" :cases ((equal bank 0) (equal bank 1) (equal bank 2) (equal bank 3)
                           (equal bank 4) (equal bank 5) (equal bank 6) (equal bank 7))
           :in-theory (union-theories '((:e ts-probability-bank-inputs)
                                        unsigned-byte-p integer-range-p (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)
          ("Subgoal 1" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-probability-bank-index-is-in-inventory
  (implies (unsigned-byte-p 3 bank) (member-equal bank '(0 1 2 3 4 5 6 7)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-probability-bank-equation
  (implies (member-equal bank '(0 1 2 3 4 5 6 7))
           (equal (svex-eval (ts-probability-bank-actual bank) env)
                  (svex-eval (ts-probability-bank-expected bank) env)))
  :hints (("Goal" :use (ts-probability-fitted-bank-0-edge ts-probability-fitted-bank-1-edge ts-probability-fitted-bank-2-edge ts-probability-fitted-bank-3-edge ts-probability-fitted-bank-4-edge ts-probability-fitted-bank-5-edge ts-probability-fitted-bank-6-edge ts-probability-fitted-bank-7-edge)
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e consp)
                                        (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-actual-state-form-denotes-real-edge
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-env-lookup (s14-public-register-key (ts-probability-path bank "bp_reg_sync"))
                                   (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (ts-probability-bank-actual bank) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                                   (name (ts-probability-path bank "bp_reg_sync"))))
           :in-theory (union-theories '(ts-probability-bank-actual) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-bank-real-edge
  (implies (and (unsigned-byte-p 3 bank) (bitp rst) (bitp rx))
           (equal (svex-env-lookup (s14-public-register-key (ts-probability-path bank "bp_reg_sync"))
                                   (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (ts-probability-bank-expected bank) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-probability-bank-index-is-in-inventory
                        ts-probability-actual-state-form-denotes-real-edge
                        (:instance ts-probability-bank-equation (env (ts-row-edge-env rst rx prior))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
