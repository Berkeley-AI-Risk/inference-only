; PC 0 copies the prior initialized tape cell through the synchronous RAM response.
(in-package "SV")

(include-book "native-fetch-reached-v2" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-intake-tape-hold" :dir :fit14-issue
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local
 (defthmd s14-special-tape-no-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
     :in-theory (enable svex-env-check-boolmasks)))))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (defthmd s14-tape-assembled-output-is-the-synchronous-response
   (implies (and (natp n) (<= n 9))
     (equal (m5d-tap-returned-word n prior rx)
            (4vec-concat n (m5d-tap-prior-q prior) 0)))
   :hints (("Goal"
     :induct (m5d-tap-returned-word n prior rx)
     :in-theory (e/d (m5d-tap-returned-word m5d-tap-q-bit
                      s14-fetch-cut-at-the-next-bit 4vec-concat-of-0)
                    (4vec-concat 4vec-rsh svex-env-lookup m5d-tap-port-bit m5d-kv-board-low)))
     ("Subgoal *1/2"
      :use ((:instance m5d-the-nine-original-tape-output-pins-are-the-prior-synchronous-result
               (p (1- n))))))))

(local
 (defthmd s14-tape-full-output-is-the-intake-tape-response
   (equal (m5d-tap-returned-word 9 prior rx)
          (s14-intake-tape-response prior))
   :hints (("Goal"
     :use ((:instance s14-tape-assembled-output-is-the-synchronous-response (n 9)))
     :in-theory (union-theories '(s14-intake-tape-response s14-scratch-base-register-word
           m5d-tap-prior-q m5d-tap-register-key (:e natp) (:e <) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-tape-payload-reads-the-known-nine-bit-response
   (let ((env (s14-public-native-base 1 rx prior))
         (word (s14-intake-tape-response prior)))
     (implies (unsigned-byte-p 9 word)
       (and (equal (svex-eval (s14-fast-source-ready :tape) env) 1)
            (equal (s14-fast-role-value :tape (s14-fast-age-two-payload env)) word))))
   :hints (("Goal"
     :use (s14-intake-tape-operand-contact-reads-the-real-response-register
           (:instance s14-intake-packed-source-field-is-the-fitted-contact
             (field "tape") (env (s14-public-native-base 1 rx prior)))
           (:instance s14-arithmetic-eval-known-word (term (s14-arithmetic-source-word "tape"))
             (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-fast-source-ready s14-fast-role-value s14-role-name
           s14-delivery-packed-field-layout acl2::loghead-identity
           unsigned-byte-p integer-range-p ifix (:e equal) (:e assoc-equal)
           (:e endp) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-pc-zero-selected-tape-fetch-captures-and-holds-the-original-copy-value
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (value (nth pos tape)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 0 i j k ell pos limit)
                  (m5d-tap-read-typed prior rx0) (m5d-tap-valid-prefix tape prior)
                  (natp pos) (< pos (len tape)) (unsigned-byte-p 9 value))
      (and (s14-intake-special-source-p :tape 0 prior rx0 rx1 rx2 value)
           (equal (s14-intake-tape-response middle) value)
           (equal (s14-intake-tape-response issue) value))))
  :hints (("Goal"
    :use ((:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view (pc 0))
          (:instance m5d-the-original-tape-word-output-on-the-next-clock-is-the-prior-position
            (n 9) (rx rx0) (next-rx rx1))
          (:instance m5d-tap-valid-prefix-necc (slot pos) (physical prior))
          (:instance s14-tape-full-output-is-the-intake-tape-response
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
            (pc 0) (age 1) (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-intake-tape-response-holds-across-the-real-age-one-clock
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-tape-payload-reads-the-known-nine-bit-response
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1))
          (:instance s14-tape-payload-reads-the-known-nine-bit-response
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2)))
    :in-theory (union-theories '(s14-intake-prefix-p s14-intake-age-two-state
          s14-intake-special-source-p (:e member-equal) (:e equal) (:e natp)
          (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defund s14-special-tape-pre-word ()
   (s14-effect-word-expression (nth 6 (s14-fetch-tape-lane)))))

(local
 (defund s14-special-tape-issue-word-miter ()
   (let ((word (s14-arithmetic-source-word "tape")))
     (s14-effect-when-equal (s14-arithmetic-known-word word) 1
       (s14-public-bit-difference (s14-special-tape-pre-word) word) 0))))

(make-event
 (let* ((term (s14-special-tape-issue-word-miter))
        (proof (s14-public-proof-for-difference term nil)))
   (value
    `(local (defthmd s14-special-tape-issue-word-miter-is-zero
       (equal (svex-eval (s14-special-tape-issue-word-miter) env) 0)
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-special-tape-issue-word-miter)) (bools nil) (proof ',proof)))
         :in-theory (union-theories '(s14-special-tape-no-masks
               (:e s14-special-tape-issue-word-miter) (:e svar-boolmasks-p)
               (:e s14-snapshot-verified-proof))
            (theory 'minimal-theory))
         :do-not-induct t)))))))

(defthmd s14-tape-held-issue-observer-and-intake-read-the-same-nine-bit-cell
  (let ((pre (s14-public-native-pre prior 1 rx))
        (word (s14-intake-tape-response prior)))
    (implies (unsigned-byte-p 9 word)
      (equal (s14-lane-word (s14-fetch-tape-lane) nil pre) word)))
  :hints (("Goal"
    :use (s14-intake-tape-operand-contact-reads-the-real-response-register
          (:instance s14-special-tape-issue-word-miter-is-zero
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
            (wires (nth 6 (s14-fetch-tape-lane))) (rst 1))
          (:instance s14-effect-fit-selects-on-real-four-valued-equality
            (a (s14-arithmetic-known-word (s14-arithmetic-source-word "tape")))
            (b 1) (yes (s14-public-bit-difference (s14-special-tape-pre-word)
                                                  (s14-arithmetic-source-word "tape")))
            (no 0) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-arithmetic-eval-known-word (term (s14-arithmetic-source-word "tape"))
            (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-special-tape-issue-word-miter s14-special-tape-pre-word
          s14-public-bit-difference-means-unequal s14-reached-arithmetic-eval-integer s14-lane-word s14-snapshot-classify-strobes
          unsigned-byte-p integer-range-p natp (:e expt) (:e s14-fetch-tape-lane)
          (:e s14-effect-word-contacts-listed) (:e nth) (:e equal) (:e natp) (:e car)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
