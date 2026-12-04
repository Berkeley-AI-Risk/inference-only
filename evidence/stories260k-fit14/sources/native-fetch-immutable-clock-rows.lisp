(in-package "SV")

(include-book "native-fetch-original-address-meaning" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-immutable-address-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-weight-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-rotary-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-bank-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-address-clock-selected-p (family prior rx)
  (equal (svex-eval (s14-fetch-rom-phase-guard family)
                    (s14-public-native-base 1 rx prior))
         1))

(defund s14-fetch-physical-instruction-rom-addresses (prior rx)
  (let* ((view (m5d-vg-cursor-view prior))
         (token (svex-eval (s14-fetch-original-physical-token-term)
                           (s14-public-native-base 1 rx prior))))
    (s14-issued-rom-addresses (nth 2 view) (nth 4 view) (nth 5 view)
                            (nth 7 view) (nth 8 view) token)))

(defthmd s14-fetch-full-fitted-rom-address-is-its-issued-clock-address
  (let* ((env (s14-public-native-base 1 rx prior))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (issued (s14-fetch-physical-instruction-rom-addresses prior rx)))
    (implies (and (member-eq family '(:weights :rotary))
                  (natp pc) (< pc 104) (4vec-p (nth 4 view))
                  (s14-fetch-address-clock-selected-p family prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks family)))
      (equal (svex-eval (s14-fetch-physical-rom-address-term family) env)
             (if (eq family :weights) (car issued) (4vec-rsh 4 (cadr issued))))))
  :hints (("Goal"
    :use (s14-fetch-physical-address-equals-the-verified-instruction-address
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
          (:instance s14-fetch-compiled-reference-address-uses-the-actual-prior-cursor
             (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-fetch-physical-instruction-rom-addresses s14-fetch-address-clock-selected-p
                 (:e equal) (:e member-equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-four-high-bits-are-the-bank-on-the-eighteen-bit-domain
   (implies (unsigned-byte-p 18 address)
     (and (natp (logtail 14 address)) (< (logtail 14 address) 16)
          (equal (loghead 4 (logtail 14 address)) (logtail 14 address))))
   :hints (("Goal"
    :use ((:instance bitops::unsigned-byte-p-of-logtail (bitops::size1 4) (bitops::size 14) (bitops::i address))
          (:instance acl2::loghead-identity (acl2::size 4) (acl2::i (logtail 14 address))))
    :in-theory (e/d (unsigned-byte-p integer-range-p natp)
                     (bitops::unsigned-byte-p-of-logtail acl2::loghead-identity))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-joining-the-weight-bank-and-offset-recovers-the-full-address
   (implies (natp address)
     (equal (+ (ash (logtail 14 address) 14) (loghead 14 address)) address))
   :hints (("Goal"
     :use ((:instance bitops::logapp-of-logtail (n 14) (x address)))
     :in-theory (e/d (logapp bitops::ash-is-expt-*-x natp) (ash bitops::logapp-of-logtail))))))

(local
 (defthmd s14-fetch-the-fitted-weight-field-has-the-routed-evaluation
   (equal (nth 19 (s14-snapshot-board-fields env))
          (svex-eval (s14-fetch-physical-rom-address-term :weights) env))
   :hints (("Goal"
     :use ((:instance s14-event-routed-nth-of-terms
             (i 19) (terms (s14-snapshot-field-equations))))
     :in-theory (union-theories '(s14-snapshot-board-fields s14-fetch-physical-rom-address-term
                   (:e natp) (:e <) (:e len) (:e s14-snapshot-field-equations) (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fetch-clock-selected-weight-row-delivers-the-issued-address-and-signed-word
  (let* ((env (s14-public-native-base 1 rx prior))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (age (nth 3 view))
         (bank (s14-fetch-bank-at-board-cut pc age env))
         (lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (flat (s14-flat-address address)))
    (implies (and (bitp rx) (natp pc) (< pc 104) (4vec-p (nth 4 view))
                  (eq (s14-effect-fetch-bank-family pc age) :weights)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :weights))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (unsigned-byte-p 18 flat)
                  (equal (car (s14-fetch-physical-instruction-rom-addresses prior rx)) flat)
                  (s14-runtime-address-matches :weights flat address)
                  (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-full-fitted-rom-address-is-its-issued-clock-address (family :weights))
          (:instance s14-fetch-selected-physical-bank-is-the-upper-four-weight-address-bits-or-the-exp-endpoint
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fetch-enabled-weight-observer-samples-the-low-fourteen-bits-of-the-full-address
             (bank (s14-fetch-bank-at-board-cut (nth 2 (m5d-vg-cursor-view prior))
                        (nth 3 (m5d-vg-cursor-view prior)) (s14-public-native-base 1 rx prior))))
          (:instance s14-fit14-enabled-weight-row-carries-the-original-address-and-signed-operand
             (bank (s14-fetch-bank-at-board-cut (nth 2 (m5d-vg-cursor-view prior))
                        (nth 3 (m5d-vg-cursor-view prior)) (s14-public-native-base 1 rx prior))))
          (:instance s14-fetch-four-high-bits-are-the-bank-on-the-eighteen-bit-domain
             (address (s14-flat-address address)))
          (:instance s14-fetch-joining-the-weight-bank-and-offset-recovers-the-full-address
             (address (s14-flat-address address)))
          (:instance s14-fetch-the-fitted-weight-field-has-the-routed-evaluation
             (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e equal) (:e member-equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-clock-selected-rotary-row-delivers-the-issued-address-and-signed-word
  (let* ((env (s14-public-native-base 1 rx prior))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (lane (s14-fetch-rotary-lane))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (flat (s14-flat-address address)))
    (implies (and (bitp rx) (natp pc) (< pc 104) (4vec-p (nth 4 view))
                  (s14-fetch-address-clock-selected-p :rotary prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :rotary))
                  (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (unsigned-byte-p 10 flat)
                  (equal (4vec-rsh 4 (cadr (s14-fetch-physical-instruction-rom-addresses prior rx))) flat)
                  (s14-runtime-address-matches :rotary flat address)
                  (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-full-fitted-rom-address-is-its-issued-clock-address (family :rotary))
          s14-fetch-rotary-observer-samples-the-complete-fitted-index
          s14-fit14-enabled-rotary-row-carries-the-original-address-and-signed-operand)
    :in-theory (union-theories '(s14-snapshot-classify-strobes unsigned-byte-p integer-range-p natp
                  (:e equal) (:e member-equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
