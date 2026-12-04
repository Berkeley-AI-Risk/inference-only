(in-package "SV")

(include-book "qualified-rom-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "observer-address-identities" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-fetch-particular-argument-has-the-catalog-identity
   (implies (and (member-equal arg args) (s14-check-lane-all-identities args index))
     (s14-check-lane-operand-identity arg index))
   :hints (("Goal" :induct (s14-check-lane-all-identities args index)
     :in-theory (e/d (s14-check-lane-all-identities member-equal)
                     (s14-check-lane-operand-identity))))))

(local
 (defthmd s14-fetch-registered-rotary-bit-address-drops-four-zeroes
   (implies (natp address)
     (equal (4vec-rsh 4 (* 16 address)) address))
   :hints (("Goal"
     :use ((:instance bitops::logtail-of-ash (bitops::sh2 4) (bitops::sh1 4) (bitops::x address))
           (:instance bitops::ash-is-expt-*-x (bitops::n 4) (bitops::x address)))
     :in-theory (e/d (4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower
                       4vec 2vec 2vec->val 2vec-p ifix natp bitops::ash-of-n-0)
                     (ash logtail bitops::logtail-of-ash bitops::ash-is-expt-*-x))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-source-arguments-are-also-in-the-listed-operands
   (implies (member-equal arg (cdr args)) (member-equal arg args))
   :hints (("Goal" :expand ((member-equal arg args))))))

(local
 (defthmd s14-fetch-immutable-role-requires-an-address-expression
   (implies (member-eq (s14-read-bank arg) '(:weights :rotary))
     (consp arg))
   :hints (("Goal"
     :in-theory (union-theories '(s14-read-bank (:e member-equal))
                                  (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-immutable-families-are-weight-or-rotary
   (iff (member-equal bank '(:weights :rotary))
        (or (eq bank :weights) (eq bank :rotary)))
   :hints (("Goal" :in-theory (enable member-equal)))))

(local
 (defthmd s14-fetch-rotary-ten-bit-address-is-natural
   (implies (unsigned-byte-p 10 word) (natp word))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(defthmd s14-fetch-compiled-immutable-instruction-selects-the-exact-reference-address
  (let* ((ins (nth pc *s14-pc-insns*))
         (index (s14-issued-rom-index i j k ell pos))
         (address (acl2::tp-address arg index))
         (flat (s14-flat-address address))
         (issued (s14-issued-rom-addresses pc i j ell pos token)))
    (implies (and (natp pc) (< pc 104)
                  (s14-in-address-domain pc i j k ell pos token 0)
                  (member-equal arg (cddr ins))
                  (member-eq (s14-read-bank arg) '(:weights :rotary)))
      (and (s14-runtime-address-matches (s14-read-bank arg) flat address)
           (if (eq (s14-read-bank arg) :weights)
               (and (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*)
                    (unsigned-byte-p 18 flat)
                    (equal (car issued) flat))
             (and (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*)
                  (unsigned-byte-p 10 flat)
                  (equal (4vec-rsh 4 (cadr issued)) flat))))))
  :hints (("Goal"
    :use ((:instance s14-immutable-instruction-arguments-have-the-native-rom-addresses (arg0 0))
          (:instance s14-selected-immutable-operand-obeys-the-native-address
             (args (cddr (nth pc *s14-pc-insns*))) (index (s14-issued-rom-index i j k ell pos))
             (w (car (s14-issued-rom-addresses pc i j ell pos token)))
             (r (cadr (s14-issued-rom-addresses pc i j ell pos token))))
          (:instance s14-all-104-qualified-instructions-establish-their-selected-trained-tensor-domain (arg0 0))
          (:instance s14-member-argument-of-a-qualified-rom-site-has-its-model-index-and-clock
             (args (cddr (nth pc *s14-pc-insns*))) (index (s14-issued-rom-index i j k ell pos)))
          (:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index
             (addr (acl2::tp-address arg (s14-issued-rom-index i j k ell pos))))
          (:instance s14-fetch-registered-rotary-bit-address-drops-four-zeroes
             (address (s14-flat-address (acl2::tp-address arg (s14-issued-rom-index i j k ell pos)))))
          (:instance s14-every-observed-flat-address-names-the-exact-m1-tensor-or-state-slot (arg0 0))
          (:instance s14-fetch-particular-argument-has-the-catalog-identity
             (args (cdr (nth pc *s14-pc-insns*))) (index (s14-issued-rom-index i j k ell pos)))
          (:instance s14-fetch-source-arguments-are-also-in-the-listed-operands
             (args (cdr (nth pc *s14-pc-insns*))))
          s14-fetch-immutable-role-requires-an-address-expression
          (:instance s14-fetch-rotary-ten-bit-address-is-natural
            (word (s14-flat-address (acl2::tp-address arg (s14-issued-rom-index i j k ell pos))))))
    :cases ((eq (s14-read-bank arg) :weights))
    :in-theory (set-difference-theories (union-theories '(s14-site-rom-domains s14-runtime-lane-identities-match-the-decoded-site
                 s14-check-lane-operand-identity s14-issued-rom-index
                 s14-fetch-immutable-families-are-weight-or-rotary (:e member-equal)
                 (:e equal) (:e <) (:e consp) atom car-cons cdr-cons)
                 (theory 'minimal-theory)) '((:e acl2::force)))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-compiled-embedding-selects-the-exact-token-and-column
  (let* ((address (list :rom :emb 0 token i))
         (flat (s14-flat-address address)))
    (implies (and (natp pc) (< pc 104) (eq (car (nth pc *s14-pc-insns*)) :embed)
                  (s14-in-address-domain pc i j k ell pos token 0))
      (and (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*)
           (unsigned-byte-p 18 flat)
           (s14-runtime-address-matches :weights flat address)
           (equal (car (s14-issued-rom-addresses pc i j ell pos token)) flat))))
  :hints (("Goal"
    :use ((:instance s14-immutable-instruction-arguments-have-the-native-rom-addresses (arg0 0))
          (:instance s14-all-104-qualified-instructions-establish-their-selected-trained-tensor-domain (arg0 0))
          (:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr (list :rom :emb 0 token i)))
          (:instance s14-every-observed-flat-address-names-the-exact-m1-tensor-or-state-slot (arg0 0)))
    :in-theory (union-theories '(s14-site-rom-domains s14-runtime-lane-identities-match-the-decoded-site
                 (:e equal) (:e <) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
