(in-package "SV")
(include-book "observer-all-enables" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "observer-read-order" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; Post-edge native Q supplies read payloads. Both physical CE pins must be
; observed to extract the complete storage mask. The tape write bit is wholly
; independent of read-source classification, including stand-alone APPEND.
(defun s14-operand-fetch-banks-at-age (pc age)
 (let* ((d (nth pc *s14-native-observer-roles*)) (op (car d))
        (roles (s14-role-names (cadr d))) (indexed (member-eq op '(:embed :lut))))
   (remove-eq :immediate
     (cond ((eql age 0) (if indexed (butlast roles 1) roles))
           ((and (eql age 1) indexed) (last roles))
           (t nil)))))
(defun s14-service-instruction-read-mask (pc age ell weight arg live tape-write)
 (let ((core (if live (s14-expected-word-row-enable-pairs acl2::*s14-core-lane-enable-families*
                   (nth pc *s14-pc-insns*) age ell weight arg) 0))
       (tape (if (and live (eql pc 0) (eql age 0)) 1 0)))
   (logapp 92 core (logapp 1 tape tape-write))))

(defun s14-sampled-storage-strobes (lanes pre)
 (if (endp lanes) 0
   (let ((r (s14-probe-bit (nth 2 (car lanes)) pre))
         (w (s14-probe-bit (nth 3 (car lanes)) pre)) (hi (s14-sampled-storage-strobes (cdr lanes) pre)))
     (if (and (bitp r) (bitp w) (natp hi)) (logapp 2 (+ r (* 2 w)) hi) :unobserved))))
(defun s14-captured-reads-at-mask (lanes idx mask pre post)
 (if (endp lanes) nil
   (let* ((lane (car lanes)) (rest (s14-captured-reads-at-mask (cdr lanes) (1+ (nfix idx)) (logtail 2 mask) pre post)))
     (if (logbitp 0 mask)
       (cons (list (car lane) idx (s14-lane-address lane nil pre) (s14-lane-word lane nil post)) rest)
       rest))))
(defthm s14-packed-strobe-bits
 (implies (and (bitp r) (bitp w) (natp hi))
  (and (equal (logbitp 0 (logapp 2 (+ r (* 2 w)) hi)) (eql r 1))
       (equal (logtail 2 (logapp 2 (+ r (* 2 w)) hi)) hi)))
 :hints (("Goal" :cases ((eql r 1) (eql w 1)) :in-theory (enable bitp))))
(defun s14-row-mask-induction (lanes idx)
 (if (endp lanes) idx (s14-row-mask-induction (cdr lanes) (1+ (nfix idx)))))
(defthmd s14-captured-read-rows-are-exactly-the-sampled-port-read-events
 (implies (natp (s14-sampled-storage-strobes lanes pre))
   (equal (s14-captured-reads-at-mask lanes idx (s14-sampled-storage-strobes lanes pre) pre post)
          (s14-active-physical-rows lanes idx nil pre post)))
 :hints (("Goal" :induct (s14-row-mask-induction lanes idx)
                 :in-theory (e/d (s14-sampled-storage-strobes s14-captured-reads-at-mask s14-active-physical-rows)
                                 (s14-probe-bit s14-lane-address s14-lane-word logapp logtail logbitp bitp)))))
(defun s14-enabled-read-count (bank lanes mask)
 (if (endp lanes) 0
    (+ (if (and (eq (caar lanes) bank) (logbitp 0 mask)) 1 0)
       (s14-enabled-read-count bank (cdr lanes) (logtail 2 mask)))))
(defun s14-fetched-bank-count (bank rows)
 (if (endp rows) 0 (+ (if (eq (caar rows) bank) 1 0) (s14-fetched-bank-count bank (cdr rows)))))
(defthm s14-count-of-reads-selected-by-mask
 (equal (s14-fetched-bank-count bank (s14-captured-reads-at-mask lanes idx mask pre post))
        (s14-enabled-read-count bank lanes mask))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
                 :in-theory (disable s14-lane-address s14-lane-word logtail logbitp))))
(defun s14-row-capacity-counts-p (families lanes mask wanted)
 (if (endp families) t
    (and (equal (s14-enabled-read-count (car families) lanes mask) (if (member-eq (car families) wanted) 1 0))
         (s14-row-capacity-counts-p (cdr families) lanes mask wanted))))
(defconst *s14-read-bank-families* (remove-duplicates-equal (strip-cars acl2::*s14-native-event-lanes*)))
(defun s14-whole-operand-fetch-schedule-p (pc age ell weight arg live tape-write)
 (s14-row-capacity-counts-p *s14-read-bank-families* acl2::*s14-native-event-lanes*
       (s14-service-instruction-read-mask pc age ell weight arg live tape-write)
       (and live (s14-operand-fetch-banks-at-age pc age))))

(defun s14-real-row-count-claims (pcs)
 (if (endp pcs) nil
    (let* ((pc (car pcs)) (name (acl2::packn-pos (list 's14-real-row-count-pc- pc) 's14-role-capacity-p)))
      (cons `(fgl::def-fgl-thm ,name
              (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 3 ell) (< ell 5)
                            (unsigned-byte-p 18 weight) (unsigned-byte-p 64 arg) (booleanp live) (bitp tape-write))
                       (s14-whole-operand-fetch-schedule-p ,pc age ell weight arg live tape-write)) :rule-classes nil)
            (s14-real-row-count-claims (cdr pcs))))))
(make-event (cons 'progn (s14-real-row-count-claims (reverse (s14-native-enable-site-range 104)))))
(defun s14-fetch-count-ranges (n)
 (if (zp n) nil
   (let* ((name (acl2::packn-pos (list 's14-fetch-count-below- n) 's14-fetched-bank-count))
          (case-name (acl2::packn-pos (list 's14-real-row-count-pc- (1- n)) 's14-fetched-bank-count))
          (prev (acl2::packn-pos (list 's14-fetch-count-below- (1- n)) 's14-fetched-bank-count)))
    (cons `(local (defthm ,name
          (implies (and (natp pc) (< pc ,n) (unsigned-byte-p 7 age) (unsigned-byte-p 3 ell) (< ell 5)
                            (unsigned-byte-p 18 weight) (unsigned-byte-p 64 arg) (booleanp live) (bitp tape-write))
              (s14-whole-operand-fetch-schedule-p pc age ell weight arg live tape-write))
          :hints (("Goal" :cases ((eql pc ,(1- n))) :use ,(if (eql n 1) (list case-name) (list case-name prev))
                   :in-theory (e/d (natp) (s14-whole-operand-fetch-schedule-p unsigned-byte-p bitp))))
          :rule-classes nil))
      (s14-fetch-count-ranges (1- n))))))
(make-event (cons 'progn (reverse (s14-fetch-count-ranges 104))))
(defthmd s14-all-104-physical-read-schedules-have-exactly-one-row-per-needed-value
 (implies (and (natp pc) (< pc 104) (unsigned-byte-p 7 age) (unsigned-byte-p 3 ell) (< ell 5)
               (unsigned-byte-p 18 weight) (unsigned-byte-p 64 arg) (booleanp live) (bitp tape-write))
          (s14-whole-operand-fetch-schedule-p pc age ell weight arg live tape-write))
 :hints (("Goal" :use s14-fetch-count-below-104 :in-theory (theory 'minimal-theory))))
