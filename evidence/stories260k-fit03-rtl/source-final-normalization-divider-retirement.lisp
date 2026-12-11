(in-package "SV")
(include-book "reference-final-normalization-division-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-pre-head-divider-result-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-precise-final-divider-input-encodes-the-reference-integer-numerator
  (implies (signed-byte-p 64 a)
    (and (unsigned-byte-p 64 (loghead 64 a))
         (equal (logext 64 (loghead 64 a)) a)))
  :hints (("Goal" :in-theory (enable bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(local (defthmd s03-the-positive-final-divider-input-fits-its-unsigned-port
  (implies (and (posp den) (signed-byte-p 48 den))
    (and (unsigned-byte-p 64 den) (not (equal den 0))))
  :hints (("Goal" :in-theory (enable posp signed-byte-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-canonical-final-division-result-depends-only-on-the-two-reference-operands
  (let* ((rom (acl2::stories260k-fixed-rom))
         (tx (acl2::s03-reference-final-normalization-division lane rom tape))
         (args (cadr tx)))
    (implies (natp lane)
      (equal (nth 3 tx)
             (acl2::tp-value :div (list (list :immediate (cadar args)) (list :immediate (cadadr args)))))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-division-transaction-reads-the-reference-numerator-and-root
                            (acl2::lane lane) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
           :in-theory (e/d (acl2::tp-value)
                           (acl2::stories260k-fixed-rom acl2::tp-read acl2::s03-reference-final-normalization-division
                            acl2::s03-reference-final-normalization-division-ram max round floor))
           :do-not-induct t))))

(defthm stories260k-fit03-a-final-normalization-divider-that-accepted-the-reference-operands-retires-the-reference-word
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (tx (acl2::s03-reference-final-normalization-division lane (acl2::stories260k-fixed-rom) tape))
       (x (loghead 64 (cadar (cadr tx))))
       (d (cadadr (cadr tx)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64)
                  (acl2::m5dp-token-list-p tape)
                  (equal (car pins) 1) (equal (s03-head-contact "op" pre) 9)
                  (unsigned-byte-p 6 iter) (bitp neg) (bitp zero) (unsigned-byte-p 64 divisor)
                  (s14-div-wordsp (list shift q remn)) (unsigned-byte-p 64 value) (bitp fault)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state 127 x d cold)))
      (equal (s03-head-contact "result" pre) (loghead 64 (nth 3 tx)))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
                            (acl2::lane lane) (acl2::tape tape))
                 s03-the-canonical-final-division-result-depends-only-on-the-two-reference-operands
                 (:instance s03-the-precise-final-divider-input-encodes-the-reference-integer-numerator
                            (a (cadar (cadr (acl2::s03-reference-final-normalization-division
                                            lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance s03-the-positive-final-divider-input-fits-its-unsigned-port
                            (den (cadadr (cadr (acl2::s03-reference-final-normalization-division
                                               lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance stories260k-fit03-the-selected-divider-retirement-result-bus-carries-the-reference-quotient-bits
                            (x (loghead 64 (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                        lane (acl2::stories260k-fixed-rom) tape)))))
                            (d (cadadr (cadr (acl2::s03-reference-final-normalization-division
                                             lane (acl2::stories260k-fixed-rom) tape))))))
           :in-theory (union-theories '(s14-div-idle-inputsp) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
