(in-package "SV")
(include-book "source-pre-head-fetch-reference-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; Ordinary arguments come from the registered operand buses. Embedding and
; exponential lookup append one word from their indexed ROM response.
(defun s03-issued-word-matches-each-reference-argument-p (args words op pre)
  (if (endp args)
      (not args)
    (and (consp (car args)) (consp (cdar args)) (not (cddar args))
         (equal (cadar args)
                (if (endp words)
                    (case op
                      (:embed (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
                      (:lut (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
                      (otherwise :unobserved))
                  (s260-pin-word (car words) 64 t)))
         (s03-issued-word-matches-each-reference-argument-p (cdr args) (cdr words) op pre))))

(local (defthmd s03-a-two-field-argument-is-the-list-of-its-address-and-value
  (implies (and (consp arg) (consp (cdr arg)) (not (cddr arg)))
    (equal (list (car arg) (cadr arg)) arg))
  :hints (("Goal" :use ((:instance acl2::cons-car-cdr (x arg))
                        (:instance acl2::cons-car-cdr (x (cdr arg))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-matching-physical-row-contains-the-reference-argument-address
  (implies (equal row (cons role argument))
    (equal (cadr row) (car argument)))
  :hints (("Goal"
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defun s03-observed-argument-list-induction (roles args words)
  (if (endp roles) (list args words)
    (s03-observed-argument-list-induction (cdr roles) (cdr args) (cdr words)))))

(defthmd s03-constant-role-addresses-and-exact-issued-words-determine-the-complete-ordered-argument-list
  (implies (and (s03-operand-roles-read-their-numbered-reference-arguments-p roles args earlier-reads)
                (s03-issued-word-matches-each-reference-argument-p args words op pre))
    (equal (s260-observed-args roles earlier-reads words op pre) args))
  :hints (("Goal"
           :induct (s03-observed-argument-list-induction roles args words)
           :in-theory (union-theories '(s03-operand-roles-read-their-numbered-reference-arguments-p
                                        s03-issued-word-matches-each-reference-argument-p
                                        s260-observed-args s03-observed-argument-list-induction endp atom car-cons cdr-cons cons-equal
                                        (:e consp) (:e equal) acl2::cons-car-cdr acl2::default-cdr)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize))
          ("Subgoal *1/2"
           :expand ((s03-issued-word-matches-each-reference-argument-p args words op pre))
           :use ((:instance s03-a-two-field-argument-is-the-list-of-its-address-and-value
                            (arg (car args)))
                 (:instance s03-the-matching-physical-row-contains-the-reference-argument-address
                            (row (assoc-equal (car roles) earlier-reads))
                            (role (car roles)) (argument (car args)))))))

(defthmd s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
  (implies (and (posp width) (signed-byte-p width word))
    (equal (s260-pin-word (loghead width word) width t) word))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::cancel-loghead-under-logext acl2::logext-identity acl2::loghead-identity)
           :do-not-induct t)))

(defthmd s03-an-issued-unsigned-word-recovers-the-reference-value-from-its-bit-encoding
  (implies (and (natp width) (unsigned-byte-p width word))
    (equal (s260-pin-word (loghead width word) width nil) word))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2 acl2::loghead-identity)
           :do-not-induct t)))
