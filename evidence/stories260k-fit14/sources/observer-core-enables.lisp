(in-package "SV")
(include-book "observer-lanes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "lane-enable-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; Each of the 46 core rows contributes the physical read bit followed by its
; physical write bit. The separately bound service tape is the 47th row.
(defun s14-core-word-families-and-bases (rows)
 (if (endp rows) nil
   (if (eq (caar rows) :tape) (s14-core-word-families-and-bases (cdr rows))
     (cons (take 2 (car rows)) (s14-core-word-families-and-bases (cdr rows))))))
(assert-event (and (equal (len acl2::*s14-core-lane-enable-outputs*) 92)
      (equal acl2::*s14-core-lane-enable-families*
             (s14-core-word-families-and-bases acl2::*s14-native-event-lanes*))))
(defconst *s14-all-live-lane-expression*
 (let* ((gates (s14-native-compile acl2::*s14-core-lane-enable-gates*
                      (s14-model-native-cuts acl2::*s14-core-lane-enable-cuts* nil)))
        (expr (s14-native-pack-bits (s14-native-lookup acl2::*s14-core-lane-enable-outputs* gates))))
     (prog2$ (fast-alist-free gates) expr)))
(defun s14-core-word-row-enables (pc age ell i j pos weight arg other busy fault rst permit)
 (let ((env (pairlis$ '("pc" "age" "ell" "i" "j" "pos" "weight" "arg" "other" "busy" "fault" "rst" "permit")
                      (list pc age ell i j pos weight arg other busy fault rst permit))))
     (with-fast-alist env (svex-eval *s14-all-live-lane-expression* env))))
(defun s14-expected-word-row-enable-pairs (rows insn age ell weight arg)
 (if (endp rows) 0
   (let* ((bank (caar rows)) (base (cadar rows)) (op (car insn)) (args (cddr insn))
          (selected
           (case bank
             (:weights (eql (ash (logtail 14 weight) 14) base))
             ((:kc :vc) (eql (if (< ell 4) 0 16384) base))
             (:exp (eql (if (< (logext 64 arg) 4096) 0 4096) base))
             (otherwise t)))
          (fetch (and selected (or (and (eql age 0) (s14-uses-bank args bank))
                                   (and (eql age 1) (or (and (eq op :embed) (eq bank :weights))
                                                         (and (eq op :lut) (eq bank :exp)))))))
          (write (and selected (eql age (if (member-eq op '(:isqrt :div)) 127 7)) (eq (caadr insn) bank))))
     (logapp 2 (+ (if fetch 1 0) (if write 2 0))
               (s14-expected-word-row-enable-pairs (cdr rows) insn age ell weight arg)))))
(defun s14-complete-core-lane-enables-refine (pc age ell i j pos weight arg other busy fault rst permit)
 (equal (s14-core-word-row-enables pc age ell i j pos weight arg other busy fault rst permit)
        (if (and (eql busy 1) (eql fault 0) (eql rst 1) (eql permit 1))
            (s14-expected-word-row-enable-pairs acl2::*s14-core-lane-enable-families*
                                 (nth pc *s14-pc-insns*) age ell weight arg) 0)))
(defun s14-live-lane-domain (pc age ell i j pos weight arg other busy fault rst permit)
 (and (unsigned-byte-p 7 age) (unsigned-byte-p 3 ell) (< ell 5)
      (unsigned-byte-p 9 i) (unsigned-byte-p 8 j) (unsigned-byte-p 7 pos)
      (implies (member-equal pc '(38 39)) (< i 32))
      (implies (member-equal pc '(43 51)) (and (< i 8) (<= j pos)))
      (unsigned-byte-p 18 weight) (unsigned-byte-p 64 arg) (unsigned-byte-p 549 other)
      (bitp busy) (bitp fault) (bitp rst) (bitp permit)))
(defun s14-complete-live-lane-claims (pcs)
 (if (endp pcs) nil
   (let* ((pc (car pcs)) (name (acl2::packn-pos (list 's14-all-native-word-row-strobes-pc- pc) 's14-core-word-row-enables)))
     (cons `(fgl::def-fgl-thm ,name
              (implies (s14-live-lane-domain ,pc age ell i j pos weight arg other busy fault rst permit)
                       (s14-complete-core-lane-enables-refine ,pc age ell i j pos weight arg other busy fault rst permit))
              :rule-classes nil)
           (s14-complete-live-lane-claims (cdr pcs))))))
(defun s14-native-enable-site-range (n)
 (if (zp n) nil (cons (1- n) (s14-native-enable-site-range (1- n)))))
(make-event (cons 'progn (s14-complete-live-lane-claims (reverse (s14-native-enable-site-range 104)))))

; Build successive ranges to discharge each of the 104 concrete FGL obligations once.
(defun s14-nested-enable-claims (n)
 (if (zp n) nil
  (let ((claim (acl2::packn-pos (list 's14-all-core-rows-below- n) 's14-core-word-row-enables))
        (specific (acl2::packn-pos (list 's14-all-native-word-row-strobes-pc- (1- n)) 's14-core-word-row-enables))
        (previous (acl2::packn-pos (list 's14-all-core-rows-below- (1- n)) 's14-core-word-row-enables)))
    (cons `(local (defthm ,claim
              (implies (and (natp pc) (< pc ,n) (s14-live-lane-domain pc age ell i j pos weight arg other busy fault rst permit))
                       (s14-complete-core-lane-enables-refine pc age ell i j pos weight arg other busy fault rst permit))
              :hints (("Goal" :cases ((equal pc ,(1- n))) :use ,(if (equal n 1) (list specific) (list specific previous))
                      :in-theory (e/d (natp) (s14-live-lane-domain s14-complete-core-lane-enables-refine))))
              :rule-classes nil))
       (s14-nested-enable-claims (1- n))))))
(make-event (cons 'progn (reverse (s14-nested-enable-claims 104))))
(defthm s14-all-92-native-core-word-port-strobes-refine-every-m1-instruction
 (implies (and (natp pc) (< pc 104) (s14-live-lane-domain pc age ell i j pos weight arg other busy fault rst permit))
          (s14-complete-core-lane-enables-refine pc age ell i j pos weight arg other busy fault rst permit))
 :hints (("Goal" :use s14-all-core-rows-below-104 :in-theory (theory 'minimal-theory)))
 :rule-classes nil)
