(in-package "SV")

(include-book "native-fetch-literal-rom-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-original-immutable-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-reference-cursor-aligned-p (prior ref)
  (let* ((view (m5d-vg-cursor-view prior))
         (rom (acl2::stories260k-fixed-rom))
         (pc (nth 2 view)) (age (nth 3 view))
         (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (and (equal view (list 1 0 pc age i j k ell pos limit))
         (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
         (acl2::m5d-engine-valid rom ref)
         (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor view)))))

(defthmd s14-fetch-one-active-row-routes-its-original-address-and-value
  (implies (and (equal (car lane) family) (atom family)
                (equal (s14-probe-bit (nth 2 lane) pre) 1)
                (equal (s14-lane-address lane nil pre) (car arg))
                (equal (s14-lane-word lane nil post) (cadr arg)))
    (s14-fetch-each-argument-routed-p
      (list family) (s14-active-physical-rows (list lane) lane-id nil pre post) (list arg)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-fetch-each-argument-routed-p s14-active-physical-rows s14-role-name
                 assoc-equal car-cons cdr-cons (:e endp) (:e zp) (:e nfix) (:e binary-+) (:e nth)
                 (:e equal) (:e consp) (:e car) (:e cdr) (:e atom) nth (:type-prescription nfix))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fit14-active-age-zero-immutable-row-routes-a-literal-original-phase-argument
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (family (s14-read-bank arg))
         (env (s14-public-native-base 1 rx prior))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref))
         (rom (acl2::stories260k-fixed-rom))
         (bank (s14-fetch-bank-at-board-cut pc 0 env))
         (lane (if (eq family :weights) (s14-fetch-weight-lane bank) (s14-fetch-rotary-lane)))
         (address (s14-fetch-clock-template-rom-address arg prior))
         (operand (list address (acl2::tp-read address ram rom tape))))
    (implies (and (bitp rx) (natp pc) (< pc 104) (equal (nth 3 view) 0)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (eq (car arg) :rom) (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                  (not (member-eq (car (nth pc *s14-pc-insns*)) '(:embed :lut)))
                  (or (eq family :weights) (eq family :rotary))
                  (s14-fetch-address-clock-selected-p family prior rx)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks family))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (if (eq family :weights)
                      (and (eq (s14-effect-fetch-bank-family pc 0) :weights)
                           (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                           (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank)))
                    (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks))))
      (and (member-equal operand (s14-fetch-m1-phase-arguments ref rom))
           (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post) (cadr operand)))))
  :hints (("Goal"
    :cases ((eq (s14-read-bank arg) :weights))
    :use ((:instance s14-fit14-weight-row-matches-the-original-age-zero-operand
                     (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fit14-rotary-row-matches-the-original-age-zero-operand
                     (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fetch-age-zero-immutable-argument-is-in-the-literal-m1-phase
                     (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
                     (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
                     (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
                     (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p s14-fetch-clock-template-rom-address
                   (:e member-equal) (:e equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-matching-counter-environments-have-the-issued-column
   (implies (and (natp i)
                 (s14-scratch-two-counter-envs-match (s14-issued-rom-index i j k ell pos) index))
     (equal (acl2::tp-index 'acl2::i index) i))
   :hints (("Goal"
     :in-theory (enable s14-scratch-two-counter-envs-match s14-issued-rom-index
                         acl2::tp-index acl2::tp-get pairlis$ natp)
     :do-not-induct t))))

(local
 (defthmd s14-fetch-the-literal-embed-appends-its-one-trained-read
   (let* ((token (acl2::tp-read '(:token) ram rom tape))
          (address (list :rom :emb 0 token i))
          (tx (acl2::tp-transaction decoded ram rom tape)))
     (implies (and (equal (car decoded) '(:embed (:x acl2::i) (:token) acl2::i))
                   (equal (acl2::tp-index 'acl2::i (cadr decoded)) i))
       (and (eq (car tx) :embed)
            (equal (last (cadr tx))
                   (list (list address (acl2::tp-read address ram rom tape)))))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices
                  atom (:e atom) (:e consp) (:e equal) (:e car) (:e cdr)
                  (:e endp) (:e member-equal) last car-cons cdr-cons binary-append)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-memory-argument-list-keeps-one-rom-operand
   (equal (s14-fetch-m1-memory-arguments (list (list (list :rom name ell row col) value)))
          (list (list (list :rom name ell row col) value)))
   :hints (("Goal" :in-theory (enable s14-fetch-m1-memory-arguments)))))

(defthmd s14-fetch-literal-age-one-embedding-phase-is-its-token-and-column-read
  (let* ((view (m5d-vg-cursor-view prior))
         (i (nth 4 view))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref))
         (rom (acl2::stories260k-fixed-rom))
         (address (s14-fetch-clock-embedding-rom-address prior ram tape)))
    (implies (and (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (nth 2 view) 1) (equal (nth 3 view) 1) (natp i))
      (equal (s14-fetch-m1-phase-arguments ref rom)
             (list (list address (acl2::tp-read address ram rom tape))))))
  :hints (("Goal"
    :use ((:instance s14-fetch-aligned-live-phase-uses-the-literal-cursor-transaction
              (pc 1) (age 1) (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
              (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
              (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-literal-decode-uses-the-issued-instruction-and-indices
              (pc 1) (age 1) (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
              (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
              (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-matching-counter-environments-have-the-issued-column
              (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
              (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
              (pos (nth 8 (m5d-vg-cursor-view prior)))
              (index (cadr (s14-fetch-literal-live-decode 1 (nth 4 (m5d-vg-cursor-view prior))
                          (nth 5 (m5d-vg-cursor-view prior)) (nth 6 (m5d-vg-cursor-view prior))
                          (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))))
          (:instance s14-fetch-the-literal-embed-appends-its-one-trained-read
              (ram (acl2::tp-get :ram ref)) (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape ref))
              (i (nth 4 (m5d-vg-cursor-view prior)))
              (decoded (s14-fetch-literal-live-decode 1 (nth 4 (m5d-vg-cursor-view prior))
                          (nth 5 (m5d-vg-cursor-view prior)) (nth 6 (m5d-vg-cursor-view prior))
                          (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))))
    :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p s14-fetch-clock-embedding-rom-address
                  s14-fetch-m1-phase-arguments s14-fetch-memory-argument-list-keeps-one-rom-operand
                  (:e nth) (:e nfix) (:e zp) (:e equal) (:e member-equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fit14-active-age-one-embedding-row-carries-the-literal-original-phase-argument
  (let* ((view (m5d-vg-cursor-view prior))
         (env (s14-public-native-base 1 rx prior))
         (bank (s14-fetch-bank-at-board-cut 1 1 env))
         (lane (s14-fetch-weight-lane bank))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (rom (acl2::stories260k-fixed-rom))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref)))
    (implies (and (bitp rx) (equal (nth 2 view) 1) (equal (nth 3 view) 1) (natp (nth 4 view))
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (s14-fetch-clock-token-matches-the-original-read prior rx ram tape)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :weights))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (equal (s14-fetch-m1-phase-arguments ref rom)
             (list (list (s14-lane-address lane nil pre) (s14-lane-word lane nil post))))))
  :hints (("Goal"
    :use (s14-fetch-literal-age-one-embedding-phase-is-its-token-and-column-read
          (:instance s14-fit14-weight-row-matches-the-original-age-one-embedding-operand
              (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '((:e nth) (:e s14-effect-fetch-bank-family)
                 (:e natp) (:e <) (:e car) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
