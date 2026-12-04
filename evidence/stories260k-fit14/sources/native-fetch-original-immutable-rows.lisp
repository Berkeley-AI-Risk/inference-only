(in-package "SV")

(include-book "native-fetch-original-rom-arguments" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-immutable-clock-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-clock-rom-address-domain (prior rx)
  (let ((view (m5d-vg-cursor-view prior))
        (token (svex-eval (s14-fetch-original-physical-token-term)
                         (s14-public-native-base 1 rx prior))))
    (s14-in-address-domain (nth 2 view) (nth 4 view) (nth 5 view)
                          (nth 6 view) (nth 7 view) (nth 8 view) token 0)))

(defund s14-fetch-clock-template-rom-address (arg prior)
  (let ((view (m5d-vg-cursor-view prior)))
    (acl2::tp-address arg (s14-issued-rom-index (nth 4 view) (nth 5 view)
                         (nth 6 view) (nth 7 view) (nth 8 view)))))

(defund s14-fetch-clock-token-matches-the-original-read (prior rx ram tape)
  (equal (svex-eval (s14-fetch-original-physical-token-term)
                   (s14-public-native-base 1 rx prior))
         (acl2::tp-read '(:token) ram (acl2::stories260k-fixed-rom) tape)))

(defund s14-fetch-clock-embedding-rom-address (prior ram tape)
  (list :rom :emb 0
        (acl2::tp-read '(:token) ram (acl2::stories260k-fixed-rom) tape)
        (nth 4 (m5d-vg-cursor-view prior))))

(local
 (defthmd s14-fetch-reference-address-domain-i-is-a-vector
   (implies (s14-in-address-domain pc i j k ell pos token 0) (4vec-p i))
   :hints (("Goal"
    :in-theory (union-theories '(s14-in-address-domain unsigned-byte-p integer-range-p 4vec-p)
                              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-coordinate-domain-supplies-a-numeric-i
   (implies (s14-fetch-clock-rom-address-domain prior rx)
     (4vec-p (nth 4 (m5d-vg-cursor-view prior))))
   :hints (("Goal"
    :use ((:instance s14-fetch-reference-address-domain-i-is-a-vector
              (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
              (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
              (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
              (token (svex-eval (s14-fetch-original-physical-token-term)
                                (s14-public-native-base 1 rx prior)))))
    :in-theory (union-theories '(s14-fetch-clock-rom-address-domain) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-clock-operand-address-has-certified-geometry
   (let* ((view (m5d-vg-cursor-view prior))
          (pc (nth 2 view))
          (address (s14-fetch-clock-template-rom-address arg prior))
          (flat (s14-flat-address address))
          (issued (s14-fetch-physical-instruction-rom-addresses prior rx)))
     (implies (and (natp pc) (< pc 104) (s14-fetch-clock-rom-address-domain prior rx)
                   (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                   (member-eq (s14-read-bank arg) '(:weights :rotary)))
       (and (s14-runtime-address-matches (s14-read-bank arg) flat address)
            (if (eq (s14-read-bank arg) :weights)
                (and (acl2::s14-model-index-p address acl2::*s14-learned-dimensions*)
                     (unsigned-byte-p 18 flat) (equal (car issued) flat))
              (and (acl2::s14-model-index-p address acl2::*s14-rotary-dimensions*)
                   (unsigned-byte-p 10 flat) (equal (4vec-rsh 4 (cadr issued)) flat))))))
   :hints (("Goal"
     :use ((:instance s14-fetch-compiled-immutable-instruction-selects-the-exact-reference-address
              (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
              (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
              (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
              (token (svex-eval (s14-fetch-original-physical-token-term)
                                (s14-public-native-base 1 rx prior)))))
     :in-theory (union-theories '(s14-fetch-clock-rom-address-domain s14-fetch-clock-template-rom-address
                     s14-fetch-physical-instruction-rom-addresses) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-weight-row-matches-the-original-age-zero-operand
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (env (s14-public-native-base 1 rx prior))
         (bank (s14-fetch-bank-at-board-cut pc 0 env))
         (lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (address (s14-fetch-clock-template-rom-address arg prior)))
    (implies (and (bitp rx) (natp pc) (< pc 104) (equal (nth 3 view) 0)
                  (eq (s14-effect-fetch-bank-family pc 0) :weights)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (member-equal arg (cddr (nth pc *s14-pc-insns*))) (eq (s14-read-bank arg) :weights)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :weights))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
     :use (s14-fetch-clock-operand-address-has-certified-geometry
           s14-fetch-coordinate-domain-supplies-a-numeric-i
           (:instance s14-fetch-clock-selected-weight-row-delivers-the-issued-address-and-signed-word
              (address (s14-fetch-clock-template-rom-address arg prior))))
     :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) car-cons cdr-cons)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fit14-rotary-row-matches-the-original-age-zero-operand
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (env (s14-public-native-base 1 rx prior))
         (lane (s14-fetch-rotary-lane))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (address (s14-fetch-clock-template-rom-address arg prior)))
    (implies (and (bitp rx) (natp pc) (< pc 104) (equal (nth 3 view) 0)
                  (s14-fetch-address-clock-selected-p :rotary prior rx)
                  (member-equal arg (cddr (nth pc *s14-pc-insns*))) (eq (s14-read-bank arg) :rotary)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :rotary))
                  (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
     :use (s14-fetch-clock-operand-address-has-certified-geometry
           s14-fetch-coordinate-domain-supplies-a-numeric-i
           (:instance s14-fetch-clock-selected-rotary-row-delivers-the-issued-address-and-signed-word
              (address (s14-fetch-clock-template-rom-address arg prior))))
     :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) car-cons cdr-cons)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fit14-weight-row-matches-the-original-age-one-embedding-operand
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (env (s14-public-native-base 1 rx prior))
         (bank (s14-fetch-bank-at-board-cut pc 1 env))
         (lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (address (s14-fetch-clock-embedding-rom-address prior ram tape)))
    (implies (and (bitp rx) (natp pc) (< pc 104) (equal (nth 3 view) 1)
                  (eq (car (nth pc *s14-pc-insns*)) :embed)
                  (eq (s14-effect-fetch-bank-family pc 1) :weights)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (s14-fetch-clock-token-matches-the-original-read prior rx ram tape)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :weights))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (and (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
     :use (s14-fetch-coordinate-domain-supplies-a-numeric-i
           (:instance s14-fetch-compiled-embedding-selects-the-exact-token-and-column
              (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
              (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
              (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
              (token (svex-eval (s14-fetch-original-physical-token-term)
                                (s14-public-native-base 1 rx prior))))
           (:instance s14-fetch-clock-selected-weight-row-delivers-the-issued-address-and-signed-word
              (address (s14-fetch-clock-embedding-rom-address prior ram tape))))
     :in-theory (union-theories '(s14-fetch-clock-rom-address-domain s14-fetch-clock-embedding-rom-address
                 s14-fetch-clock-token-matches-the-original-read s14-fetch-physical-instruction-rom-addresses)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
