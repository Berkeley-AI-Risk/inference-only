; The old word used on FETCH is known because it is the reached, defined cell.
(in-package "SV")

(include-book "native-fetch-reached-storage-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-reached-scalars" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-initialized-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-fetch-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-scratch-bank-is-not-a-scalar-and-has-a-natural-word-width
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (and (not (assoc-eq bank *s14-physical-scalar-registers*))
          (natp (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal natp (:e natp) (:e equal) (:e consp)
          (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-defined-scratch-read-samples-the-original-known-word
  (b* ((rx (cadr pins))
       (bank (car arg))
       (layout (assoc-eq bank acl2::*s14-scratch-layout*))
       (width (cadddr layout))
       (dec (acl2::s14-cold-current-decode ref))
       (key (acl2::tp-address arg (cadr dec)))
       (probe (s14-flat-address key))
       (ram (acl2::tp-get :ram ref))
       (tape (acl2::tp-get :tape ref)))
    (implies (and layout (bitp rx)
                  (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (member-equal arg (cddar dec))
                  (equal (s14-scratch-sampled-read-enable bank prior rx) 1))
      (and (equal (s14-intake-read-source bank prior rx)
                  (loghead width (acl2::tp-read key ram rom tape)))
           (unsigned-byte-p width (s14-intake-read-source bank prior rx)))))
  :hints (("Goal"
    :use (s14-a-selected-ordinary-service-operand-captures-the-existing-original-value
          (:instance s14-intake-fitted-response-captures-or-holds (bank (car arg)) (rx (cadr pins)))
          (:instance s14-scratch-bank-is-not-a-scalar-and-has-a-natural-word-width (bank (car arg)))
          (:instance bitops::unsigned-byte-p-of-loghead
            (bitops::size (cadddr (assoc-eq (car arg) acl2::*s14-scratch-layout*)))
            (bitops::size1 (cadddr (assoc-eq (car arg) acl2::*s14-scratch-layout*)))
            (bitops::i (acl2::tp-read (acl2::tp-address arg (cadr (acl2::s14-cold-current-decode ref)))
                          (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
    :in-theory (union-theories '(s14-intake-response-bank-p s14-intake-read-enable
          s14-intake-read-response s14-scratch-fetched-word natp acl2::nfix-when-natp (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-marked-reached-scalar-source-is-the-original-known-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (width (s14-scalar-m1-width bank))
       (word (acl2::tp-read (list bank) (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (natp width)
                  (s14-scalar-literal-clock-history-inputs-p bank history 1 rom initial nil (acl2::tp-reset))
                  (acl2::s14-word-defined (list bank) marks))
      (and (equal (s14-intake-read-source bank prior rx) (loghead width word))
           (unsigned-byte-p width (s14-intake-read-source bank prior rx)))))
  :hints (("Goal"
    :use ((:instance s14-fit14-fetch-old-prefix-carries-each-defined-scalar (scratch-bank :x))
          (:instance bitops::unsigned-byte-p-of-loghead
            (bitops::size (s14-scalar-m1-width bank))
            (bitops::size1 (s14-scalar-m1-width bank))
            (bitops::i (acl2::tp-read (list bank)
                          (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup)))
                          (acl2::stories260k-fixed-rom)
                          (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup)))))))
    :in-theory (union-theories '(s14-native-defined-scalar-agrees s14-intake-read-source natp acl2::nfix-when-natp
          (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
