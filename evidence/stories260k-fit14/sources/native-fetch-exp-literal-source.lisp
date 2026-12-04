(in-package "SV")

(include-book "native-fetch-literal-rom-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "exp-binding" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-fetch-exp-reference-argument (ref)
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ram (acl2::tp-get :ram ref))
         (tape (acl2::tp-get :tape ref))
         (a (acl2::tp-read '(:a) ram rom tape))
         (address (list :rom :exp 0 0 (max 0 (min 4096 a)))))
    (list address (acl2::tp-read address ram rom tape))))

(local
 (defthmd s14-fetch-this-decode-is-an-exp-instruction
   (implies (and (or (equal pc 48) (equal pc 76))
                 (acl2::m5d-live-coordinate-p pc 1 i j k ell pos limit))
     (and (eq (car (car (s14-fetch-literal-live-decode pc i j k ell pos))) :lut)
          (equal (cddr (car (s14-fetch-literal-live-decode pc i j k ell pos))) '((:a)))))
   :hints (("Goal" :cases ((equal pc 48))
     :use ((:instance s14-fetch-literal-decode-uses-the-issued-instruction-and-indices (age 1)))
     :in-theory (union-theories '((:e nth) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-the-literal-lut-appends-its-one-exp-read
   (implies (and (equal (caar decoded) :lut) (equal (cddar decoded) '((:a))))
     (let* ((a (acl2::tp-read '(:a) ram rom tape))
            (addr (list :rom :exp 0 0 (max 0 (min 4096 a))))
            (tx (acl2::tp-transaction decoded ram rom tape)))
       (and (equal (car tx) :lut)
            (equal (last (cadr tx)) (list (list addr (acl2::tp-read addr ram rom tape)))))))
   :hints (("Goal"
     :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices last)
                     (acl2::tp-read acl2::tp-value min max)) :do-not-induct t))))

(defthmd s14-fetch-literal-age-one-lut-phase-is-its-clamped-exp-read
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-fetch-reference-cursor-aligned-p prior ref)
                  (or (equal pc 48) (equal pc 76))
                  (equal (nth 3 view) 1))
      (equal (s14-fetch-m1-phase-arguments ref rom)
             (list (s14-fetch-exp-reference-argument ref)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-aligned-live-phase-uses-the-literal-cursor-transaction
           (pc (nth 2 (m5d-vg-cursor-view prior))) (age 1)
           (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
           (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
           (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-this-decode-is-an-exp-instruction
           (pc (nth 2 (m5d-vg-cursor-view prior)))
           (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
           (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
           (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-the-literal-lut-appends-its-one-exp-read
           (ram (acl2::tp-get :ram ref)) (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape ref))
           (decoded (s14-fetch-literal-live-decode (nth 2 (m5d-vg-cursor-view prior))
                (nth 4 (m5d-vg-cursor-view prior)) (nth 5 (m5d-vg-cursor-view prior))
                (nth 6 (m5d-vg-cursor-view prior)) (nth 7 (m5d-vg-cursor-view prior))
                (nth 8 (m5d-vg-cursor-view prior))))))
    :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p s14-fetch-exp-reference-argument
              s14-fetch-m1-phase-arguments s14-fetch-m1-memory-arguments (:e zp) (:e nfix)
              (:e atom) (:e equal) (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-exp-table-is-the-frozen-training-order
   (equal (exp-words) (acl2::s14-flat-canonical-exp))))

(defthmd s14-fetch-exp-indexed-table-word-is-the-original-read
  (implies (and (natp index) (<= index 4096))
    (equal (nth index (exp-words))
           (acl2::tp-read (list :rom :exp 0 0 index) ram (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (s14-fetch-exp-table-is-the-frozen-training-order
          (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
           (acl2::addr (list :rom :exp 0 0 index)) (acl2::ram ram) (acl2::tape tape)))
    :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index acl2::s14-model-role-base
                     assoc-equal acl2::tp-product natp)
                    (exp-words (:e exp-words) acl2::s14-flat-canonical-exp
                     (:e acl2::s14-flat-canonical-exp) acl2::tp-read acl2::stories260k-fixed-rom
                     (:e acl2::stories260k-fixed-rom) nth))
    :do-not '(preprocess) :do-not-induct t)))
