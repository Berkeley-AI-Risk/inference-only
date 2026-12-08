(in-package "ACL2")

(include-book "source-model-rotary-product-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "stage-47/reference-fitted-rms-widths/reference-fitted-rms-widths" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                         tp-run-plan tp-run-block tp-count tp-read tp-write tp-decode
                         s14-reference-span s14-run-token-prefix s14-reset-layer-entry (tau-system))))

; The square scan changes the accumulator while preserving the input row.
; Carry the reference widths into the existing proof for ordinary products.

(local
 (defthmd s260-square-sites-have-their-original-block-and-earlier-plan
  (implies (and (member-equal pc '(3 60 91)) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (list (car plan)))))))
  :hints (("Goal" :cases ((equal pc 3) (equal pc 60) (equal pc 91))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd s260-square-site-enters-at-the-original-rms-zero-seed
  (implies (and (member-equal pc '(3 60 91)) (natp pos) (implies (equal pc 91) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos))
           (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc i ell pos rom tape)
             (s14-reference-span i 0 (cadr plan)
                        (tp-run-block (tp-count (car plan)) (car plan) entry rom tape)
                        rom tape))))
  :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                   (index i) (rom (stories260k-fixed-rom)))
           s260-square-sites-have-their-original-block-and-earlier-plan)
     :expand ((:free (p ram) (tp-run-plan (list p) ram (stories260k-fixed-rom) tape))
              (:free (ram) (tp-run-plan nil ram (stories260k-fixed-rom) tape)))
     :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix
                         s14-reached-rms-entry s14-m1-layer-state m5d-run-plan-append)
                   (m5d-region-blocks m5d-source-block tp-layer tp-rms take))
     :do-not-induct t))))

(defthmd s260-a-square-accumulation-prefix-leaves-the-residual-input
  (implies (and (natp n) (natp i) (<= (+ i n) 64))
           (equal (tp-read (list :x q)
                           (s14-reference-span n i (cadr (tp-rms gain :x 64 ell pos)) ram rom tape)
                           rom tape)
                  (tp-read (list :x q) ram rom tape)))
  :hints (("Goal" :induct (s14-reference-span n i (cadr (tp-rms gain :x 64 ell pos)) ram rom tape)
           :in-theory (e/d (s14-reference-span) (tp-read tp-transaction tp-decode tp-write tp-rms)))
          ("Subgoal *1/2"
           :use (s14-rms-square-transaction-at-every-lane)
           :expand ((s14-reference-span n i (cadr (tp-rms gain :x 64 ell pos)) ram rom tape))
           :in-theory (e/d (s14-input-reads-independent-of-square-stores)
                           (s14-reference-span tp-read tp-transaction tp-decode tp-write tp-rms))
           :do-not-induct t)))

(defthmd s260-all-square-sites-keep-the-trained-a16-input-and-a48-accumulator
  (let* ((rom (stories260k-fixed-rom))
         (ram (m5d-computational-prefix-at-site pc i ell pos rom tape)))
    (implies (and (member-equal pc '(3 60 91)) (natp i) (< i 64) (natp pos)
                  (implies (equal pc 91) (equal ell 0)))
             (and (signed-byte-p 16 (tp-read (list :x i) ram rom tape))
                  (signed-byte-p 48 (tp-read '(:ss) ram rom tape)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-square-site-enters-at-the-original-rms-zero-seed
                 m5d-all-three-original-reached-square-accumulators-fit-the-fitted-bank
                 (:instance s14-trained-x-is-a16-at-every-ar-fn-or-final-rms-entry
                   (q i) (gain (m5d-site-rms-gain pc)))
                 (:instance s260-a-square-accumulation-prefix-leaves-the-residual-input
                  (gain (m5d-site-rms-gain pc)) (n i) (i 0) (q i) (rom (stories260k-fixed-rom))
                  (ram (tp-run-block (tp-count (car (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos)))
                                     (car (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos))
                                     (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape)
                                     (stories260k-fixed-rom) tape))))
           :in-theory (union-theories
              '(s14-real-rms-initial-clear s14-input-reads-independent-of-square-stores
                natp (:e natp) (:e binary-+) (:e <) (:e equal))
              (theory 'minimal-theory)))))

(defthm s260-the-live-rms-square-address-is-its-one-dimensional-lane
  (implies (and (member-equal pc '(3 60 91))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
           (and (natp pos) (natp i) (< i 64) (implies (equal pc 91) (equal ell 0))
                (equal (m5d-pc-index pc ell pos i j k) i)))
  :hints (("Goal" :cases ((equal pc 3) (equal pc 60) (equal pc 91))
           :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                            m5d-flat-index m5d-pc-dim m5d-source-block
                            m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                            m5d-region-blocks m5d-source-region tp-layer tp-head
                            tp-rms tp-project tp-rope tp-attend tp-block nth nthcdr)
                           (m5d-pc-slot))
           :do-not-induct t))
  :rule-classes nil)

(defthmd s260-the-rms-square-reference-transaction-has-a48-and-a16-arguments
  (b* ((rom (stories260k-fixed-rom))
       (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
    (implies (and (member-equal pc '(3 60 91))
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
             (and (natp i) (signed-byte-p 16 (tp-read (list :x i) ram rom tape))
                  (signed-byte-p 48 (tp-read '(:ss) ram rom tape)))))
  :hints (("Goal" :use (s260-the-live-rms-square-address-is-its-one-dimensional-lane
                        s260-all-square-sites-keep-the-trained-a16-input-and-a48-accumulator)
           :in-theory (theory 'minimal-theory))))

(defthmd sv::s260-a-square-accumulation-transaction-names-its-three-stored-operands
  (b* ((tx (sv::s260-model-transaction-at-source-site pc i j k ell pos ram rom tape))
       (x (list :x i)))
    (implies (and (member-equal pc '(3 60 91)) (natp i))
             (and (equal (car tx) :mac) (equal (sv::s260-transaction-trained-product tx) 0)
                  (equal (cadr tx) (list (list '(:ss) (acl2::tp-read '(:ss) ram rom tape))
                                         (list x (acl2::tp-read x ram rom tape))
                                         (list x (acl2::tp-read x ram rom tape)))))))
  :hints (("Goal" :cases ((equal pc 3) (equal pc 60) (equal pc 91))
           :in-theory (e/d (sv::s260-model-transaction-at-source-site sv::s260-reference-index-env
                           acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get
                           sv::s260-transaction-trained-product sv::s14-b)
                          (acl2::tp-read acl2::tp-value sv::s260-address-instruction)) :do-not-induct t)))

(defthmd sv::s260-square-input-ranges-fit-source-storage-and-the-general-multiplier
  (let ((tx (sv::s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
    (implies (and (member-equal pc '(3 60 91)) (natp i)
                  (signed-byte-p 48 (acl2::tp-read '(:ss) ram rom tape))
                  (signed-byte-p 16 (acl2::tp-read (list :x i) ram rom tape)))
             (and (sv::s260-product-stored-input-domain pc tx) (sv::s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal pc 3) (equal pc 60) (equal pc 91))
           :use (sv::s260-a-square-accumulation-transaction-names-its-three-stored-operands)
           :in-theory (union-theories '(sv::s260-product-stored-input-domain sv::s260-exact-argument-position-p
                        sv::s260-product-transaction-p sv::s260-product-input-widths-p sv::s260-product-code
                        sv::s260-product-argument sv::s260-product-legal eq member-equal (:e sv::s14-op-code)
                        (:e sv::s260-encodable-immediate-p) (:e sv::s260-stored-argument-position-p)
                        (:e sv::s260-source-operand-template) (:e sv::s260-stored-operand-width) (:e sv::s260-scalar-key-p)
                        signed-byte-p integer-range-p (:e expt) (:e bitp) (:e <) (:e integerp)
                        nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal)
                        (:e consp) car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd sv::s260-the-live-square-accumulation-satisfies-the-stored-product-domain
  (implies (and (sv::s14-progress-domain q) (member-equal (nth 2 q) '(3 60 91)))
           (and (sv::s260-product-stored-input-domain (nth 2 q) (sv::s260-trained-coordinate-transaction q tape))
                (sv::s260-product-input-widths-p (sv::s260-trained-coordinate-transaction q tape))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance sv::s260-source-legal-registers-identify-live-coordinates (sv::q q))
             (:instance acl2::s260-the-rms-square-reference-transaction-has-a48-and-a16-arguments
               (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q))
               (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)) (acl2::tape tape))
             (:instance sv::s260-square-input-ranges-fit-source-storage-and-the-general-multiplier
               (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))
               (rom (acl2::stories260k-fixed-rom))
               (ram (sv::s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape))))
           :in-theory (union-theories '(sv::s260-trained-coordinate-transaction sv::s260-trained-prefix-ram
                                         sv::s260-trained-tensors-are-the-original-trained-rom)
                                      (theory 'minimal-theory)))))

(defthm sv::stories260k-rtl-the-three-reached-rms-square-accumulations-retire-the-trained-reference-result
 (b* ((rom (sv::s260-trained-tensors)) (fixed (sv::s260-source-configuration)) (ref (sv::s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (sv::s260-state-after-pins history (sv::s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (sv::s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (sv::s260-state-after-pins segment launched fixed)) (model (sv::s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (sv::s260-saved-cursor ending fixed))))
  (implies (and (acl2::tp-pins-p history) (sv::s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (sv::s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (sv::s260-compute-segment-p segment launched fixed) (sv::s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (sv::s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (sv::s260-released-before-clear-p slot ending fixed) (sv::s260-model-without-cancel slot edge rom model)
          (member-equal pc '(3 60 91)) (<= (len slot) 8))
    (and (sv::s260-compute-segment-p slot ending fixed) (sv::s260-retired-results-agree slot ending fixed edge rom model)
        (sv::s260-slot-control-position (len slot) tx (sv::s260-state-after-pins slot ending fixed) fixed rom (sv::s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use ((:instance sv::s260-a-reached-product-with-ordinary-sources-retires-correctly-when-its-inputs-fit
          (sv::history history) (sv::powerup powerup) (sv::rx rx) (sv::segment segment) (sv::slot slot))
        (:instance sv::stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
          (sv::history history) (sv::powerup powerup) (sv::rx rx) (sv::segment segment))
        (:instance sv::s260-the-live-square-accumulation-satisfies-the-stored-product-domain
           (q (sv::s260-saved-cursor (sv::s260-state-after-pins segment (mv-nth 0 (sv::s260-instrumented-rise (sv::s260-state-after-pins history (sv::s260-post-reset-state powerup) (sv::s260-source-configuration)) (list 1 rx) (sv::s260-source-configuration))) (sv::s260-source-configuration)) (sv::s260-source-configuration))) (tape (acl2::tp-get :tape (sv::s260-reference-after-pins segment (1+ (1+ (len history))) (sv::s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (sv::s260-trained-tensors) (sv::s260-reference-after-pins history 1 (sv::s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
