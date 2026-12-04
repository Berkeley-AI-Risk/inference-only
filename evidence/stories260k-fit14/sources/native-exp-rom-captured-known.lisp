(in-package "SV")
(include-book "native-exp-rom-cold-known" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-selected-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defund s14-exp-table-lane-word (lane addr)
   (let ((env (s14-exp-board-lookup-environment addr)))
     (with-fast-alist env
       (svex-eval (nth lane *s14-fitted-exp-lookup-forms*) env)))))

(local
 (defun s14-exp-rom-lane-prefix-is-binary (lane count)
   (if (zp count) t
       (and (integerp (s14-exp-table-lane-word lane (1- count)))
            (s14-exp-rom-lane-prefix-is-binary lane (1- count))))))

(local
 (defthmd s14-enumerated-fitted-exp-lane-is-binary-for-every-table-address
   (implies (and (natp lane) (< lane 8))
      (s14-exp-rom-lane-prefix-is-binary lane 4096))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories '(natp (:e s14-exp-rom-lane-prefix-is-binary))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-binary-fitted-exp-prefix-contains-only-binary-nibbles
   (implies (and (natp addr) (< addr (nfix count))
                 (s14-exp-rom-lane-prefix-is-binary lane count))
     (integerp (s14-exp-table-lane-word lane addr)))
   :hints (("Goal" :induct (s14-exp-rom-lane-prefix-is-binary lane count)
     :in-theory (enable s14-exp-rom-lane-prefix-is-binary)))))

(local
 (defthmd s14-capture-and-frame-use-the-same-physical-delay-key
   (equal (s14-exp-latch-word lane high)
          (s14-exp-native-lane-registered-word lane high))
   :hints (("Goal"
     :in-theory (union-theories '(s14-exp-latch-word s14-exp-native-lane-registered-word
                    s14-exp-disabled-lane-register s14-fitted-exp-lane-path)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-all-eight-captured-exp-lanes-use-the-authenticated-port
   (implies (and (natp lane) (< lane 8)) (s14-fitted-exp-memory-input-term lane))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories '(natp (:e s14-fitted-exp-memory-input-term))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-an-enabled-physical-exp-latch-captures-a-binary-table-nibble
  (let* ((rise (s14-exp-native-rise-expression-env prior rst rx))
         (addr (s14-exp-native-sampled-address prior rst rx))
         (next (s14-public-native-high prior rst rx)))
   (implies (and (natp lane) (< lane 8) (unsigned-byte-p 12 addr)
                 (equal (svex-eval (s14-exp-native-lane-transfer-enabled lane) rise) 1))
      (integerp (s14-exp-latch-word lane next))))
  :hints (("Goal"
    :use (s14-exp-physical-capture-uses-the-actual-sampled-address
          s14-all-eight-captured-exp-lanes-use-the-authenticated-port
          s14-physical-exponential-cut-selects-the-same-immutable-rom-lane
          (:instance s14-capture-and-frame-use-the-same-physical-delay-key
            (high (s14-public-native-high prior rst rx)))
          (:instance s14-exp-four-low-bits-of-an-integer-are-binary
            (word (s14-exp-native-cut-lane-eval lane prior rst rx)))
          s14-enumerated-fitted-exp-lane-is-binary-for-every-table-address
          (:instance s14-binary-fitted-exp-prefix-contains-only-binary-nibbles
            (addr (s14-exp-native-sampled-address prior rst rx)) (count 4096)))
    :in-theory (union-theories '(s14-exp-table-lane-word s14-exp-four-low-bits-of-an-integer-are-binary
                  unsigned-byte-p integer-range-p (:e expt) (:e nfix) natp)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
