; A selected physical ordinary read row carries its reference M1 operand pair.
(in-package "SV")

(include-book "native-joint-scratch-observer-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-observer-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-observer-enable" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-quiet-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-a-selected-fitted-ordinary-scratch-read-row-reports-the-original-operand
  (let* ((rx (cadr pins))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
         (bank (car arg)) (layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (lane (s14-native-scratch-row bank))
         (address (s14-scratch-instruction-address arg prior rx))
         (value (acl2::tp-read address ram rom tape))
         (width (cadddr layout)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  layout (member-equal arg (cddr (s14-scratch-board-instruction prior rx)))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (member-equal (s14-flat-address address) defined)
                  (s14-scratch-defined-words-agree bank prior ram defined rom tape)
                  (if (equal (nth 8 lane) 0)
                      (unsigned-byte-p width value)
                    (signed-byte-p width value)))
      (equal (s14-effect-sample-port-locations (list (list idx lane)) nil pre post)
             (list (list (car lane) idx address value)))))
  :hints (("Goal"
    :use ((:instance s14-observed-ordinary-scratch-read-enable-is-the-physical-capture-enable
             (bank (car arg)) (rx (cadr pins)))
          (:instance s14-running-ordinary-scratch-observer-address-is-the-original-m1-key
             (writep nil))
          s14-reached-enabled-initialized-ordinary-scratch-observer-reports-the-original-value)
    :in-theory (union-theories '(s14-effect-sample-port-locations endp car-cons cdr-cons
                    (:e endp) (:e s14-effect-sample-port-locations))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
