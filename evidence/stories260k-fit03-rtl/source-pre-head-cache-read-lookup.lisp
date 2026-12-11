(in-package "SV")
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-a-differently-named-physical-read-lane-cannot-hide-a-cache-read
  (implies (and (member-equal bank '(:kc :vc)) (not (equal source bank)))
    (equal (assoc-equal bank (append (s260-observed-lane gate source addr word) rest))
           (assoc-equal bank rest)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append assoc-equal member-equal
                                        car-cons cdr-cons (:e equal) (:e eql) (:e endp) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-local-read-lanes-cannot-shadow-a-packed-cache-bank
  (implies (member-equal bank '(:kc :vc))
    (equal (assoc-equal bank (append (s260-local-bank-rows banks nil pre post) rest))
           (assoc-equal bank rest)))
  :hints (("Goal"
           :induct (len banks)
           :expand ((s260-local-bank-rows banks nil pre post))
           :in-theory (union-theories '(len endp member-equal acl2::associativity-of-append acl2::append-when-not-consp
                                        s03-a-differently-named-physical-read-lane-cannot-hide-a-cache-read
                                        car-cons cdr-cons acl2::default-car acl2::default-cdr
                                        (:e equal) (:e endp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-other-physical-cache-bank-cannot-shadow-the-selected-read-row
  (implies (and (member-equal bank '(:kc :vc)) (not (equal source bank)))
    (equal (assoc-equal bank (append (s260-kv-half-row source unit half nil pre post) rest))
           (assoc-equal bank rest)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-kv-half-row
                                        s03-a-differently-named-physical-read-lane-cannot-hide-a-cache-read)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-single-cache-read-row-is-its-own-looked-up-entry
  (implies (equal halves (list (list bank key value)))
    (equal (assoc-equal bank (append halves rest)) (list bank key value)))
  :hints (("Goal"
           :in-theory (union-theories '(assoc-equal binary-append car-cons cdr-cons (:e equal) (:e endp) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-combined-observer-looks-up-the-selected-read-from-the-two-physical-cache-halves
  (let ((unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank")))
    (implies (and (member-equal bank '(:kc :vc))
                  (equal (append (s260-kv-half-row bank unit 0 nil pre post)
                                 (s260-kv-half-row bank unit 1 nil pre post))
                         (list (list bank key value))))
      (equal (assoc-equal bank (s260-source-access-rows nil pre post)) (list bank key value))))
  :hints (("Goal"
           :cases ((equal bank :kc))
           :use ((:instance s03-the-single-cache-read-row-is-its-own-looked-up-entry
                            (halves (append (s260-kv-half-row :kc "kc_mem_bank" 0 nil pre post)
                                            (s260-kv-half-row :kc "kc_mem_bank" 1 nil pre post)))
                            (rest (append (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                                          (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post)
                                          (s260-tape-row nil pre post) (s260-rom-rows pre post))))
                 (:instance s03-the-single-cache-read-row-is-its-own-looked-up-entry
                            (halves (append (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                                            (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post)))
                            (rest (append (s260-tape-row nil pre post) (s260-rom-rows pre post)))))
           :in-theory (union-theories '(s260-source-access-rows s03-local-read-lanes-cannot-shadow-a-packed-cache-bank
                                        s03-the-other-physical-cache-bank-cannot-shadow-the-selected-read-row
                                        acl2::associativity-of-append member-equal (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
