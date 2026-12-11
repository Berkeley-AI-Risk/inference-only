(in-package "SV")
(include-book "source-pre-head-fetch-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; For each argument, name the physical read row selected by its operand
; role. Immediate operands contribute no read. Reused operands name the
; same row, so the V2 matcher can consume one fetch for equal uses.
(defun s03-operand-roles-read-their-numbered-reference-arguments-p (roles args rows)
  (if (endp roles) (endp args)
    (and (consp args)
         (if (eq (car roles) :immediate)
             (and (eq (caar args) :immediate) (not (assoc-eq :immediate rows)))
           (and (consp (caar args))
                (not (eq (car roles) :unobserved-enable))
                (equal (assoc-eq (car roles) rows)
                       (list (car roles) (caar args) (cadar args)))))
         (s03-operand-roles-read-their-numbered-reference-arguments-p (cdr roles) (cdr args) rows))))

(defthmd s03-the-physical-role-lookups-denote-the-ordered-reference-reads
  (implies (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows)
    (equal (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))
           (acl2::tp-reads args owner)))
  :hints (("Goal"
           :induct (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows)
           :in-theory (union-theories '(s03-operand-roles-read-their-numbered-reference-arguments-p
                                        s260-read-rows-at-each-role s260-effect-rows acl2::tp-reads
                                        car-cons cdr-cons cons-equal endp (:e eq) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s03-matching-physical-operands-in-program-order-satisfy-the-v2-fetch-rule
  (implies (and (alistp rows) (s260-observed-read-rows-p rows)
                (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) roles)
                (s03-operand-roles-read-their-numbered-reference-arguments-p roles args rows))
    (acl2::tp-v2-effects-okp (acl2::tp-reads args owner)
      (s260-effect-rows :read owner (s260-reorder-source-reads roles rows))))
  :hints (("Goal"
           :use (s03-the-physical-role-lookups-denote-the-ordered-reference-reads
                 (:instance s260-ordered-physical-read-rows-satisfy-the-v2-read-rule
                            (expected (acl2::tp-reads args owner))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
