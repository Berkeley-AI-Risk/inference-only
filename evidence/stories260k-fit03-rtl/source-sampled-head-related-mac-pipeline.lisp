(in-package "SV")
(include-book "source-sampled-head-mac-pipeline-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-clock-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-partial-dot-bound"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-integer-mac-result-reads-as-the-signed-low-forty-bit-word
  (implies (integerp raw)
    (equal (s260-pin-word raw 40 t) (logext 40 (loghead 40 raw))))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val)
           :do-not-induct t))))

(local (defthmd s03-five-and-six-and-seven-hold-a-defined-compiled-mac-word
  (implies (and (member-equal age '(5 6 7))
                (s03-tied-logit-pipeline-matches-p prior age dot coefficient activation))
    (and (equal (nth 7 (s03-physical-head-mac-registers prior))
                (s03-tied-logit-mac-word dot coefficient activation))
         (unsigned-byte-p 64 (nth 7 (s03-physical-head-mac-registers prior)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p s03-tied-logit-mac-word
                                        bitops::unsigned-byte-p-of-loghead
                                        member-equal car-cons cdr-cons (:e equal) (:e <) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-held-pipeline-value-is-the-exact-observed-signed-retirement-and-score-word
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (value (+ (logext 40 dot) (* (logext 10 coefficient) (logext 16 activation))))
       (raw (s03-head-contact "result" pre)))
    (implies (and (s03-released-tied-logit-clock-p pre 7 row col)
                  (s03-tied-logit-pipeline-matches-p prior 7 dot coefficient activation)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (signed-byte-p 40 value))
      (and (unsigned-byte-p 64 (nth 7 (s03-physical-head-mac-registers prior)))
           (unsigned-byte-p 64 raw)
           (equal (s260-pin-word raw 40 t) value)
           (equal (loghead 40 (nth 7 (s03-physical-head-mac-registers prior))) (loghead 40 value)))))
  :hints (("Goal"
           :use ((:instance s03-five-and-six-and-seven-hold-a-defined-compiled-mac-word (age 7))
                 (:instance s03-the-released-tied-logit-result-is-the-saved-mac-register (age 7))
                 stories260k-fit03-the-physical-tied-logit-word-decodes-to-the-exact-reference-accumulation-when-in-range
                 stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                 (:instance s03-the-integer-mac-result-reads-as-the-signed-low-forty-bit-word
                            (raw (s03-tied-logit-mac-word dot coefficient activation))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e member-equal) (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthm s03-the-start-of-a-new-mac-slot-has-not-yet-fetched-its-operands
  (s03-tied-logit-pipeline-matches-p prior 0 dot coefficient activation)
  :hints (("Goal" :in-theory (union-theories '(s03-tied-logit-pipeline-matches-p (:e equal))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-sixty-four-bit-physical-mac-word-is-defined
  (implies (unsigned-byte-p 64 raw) (integerp raw))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-signed-forty-bit-mac-result-is-already-an-integer
  (implies (signed-byte-p 40 word) (equal (ifix word) word))
  :hints (("Goal" :in-theory (enable ifix signed-byte-p integer-range-p)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (source-next '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (index '(acl2::tp-get :index reference)) (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (ram '(acl2::tp-get :ram reference)) (tape '(acl2::tp-get :tape reference))
       (dot `(acl2::tp-read (list :logit ,row) ,ram ,rom ,tape))
       (weight `(acl2::tp-read (list :rom :emb 0 ,row ,col) ,ram ,rom ,tape))
       (activation `(acl2::tp-read (list :n ,col) ,ram ,rom ,tape))
       (args `((loghead 40 ,dot) (loghead 10 ,weight) (loghead 16 ,activation)))
       (next-index `(acl2::tp-get :index ,reference-next))
       (next-age `(acl2::tp-get :age ,reference-next))
       (next-row `(floor ,next-index 64)) (next-col `(mod ,next-index 64))
       (next-ram `(acl2::tp-get :ram ,reference-next)) (next-tape `(acl2::tp-get :tape ,reference-next))
       (next-args `((loghead 40 (acl2::tp-read (list :logit ,next-row) ,next-ram ,rom ,next-tape))
                   (loghead 10 (acl2::tp-read (list :rom :emb 0 ,next-row ,next-col) ,next-ram ,rom ,next-tape))
                   (loghead 16 (acl2::tp-read (list :n ,next-col) ,next-ram ,rom ,next-tape))))
       (conditions `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                     (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (defthmd stories260k-fit03-the-related-released-mac-clock-advances-the-matching-arithmetic-pipeline
         (implies (and ,@conditions
                       (equal (s03-physical-logit-row ,row prior) (loghead 40 ,dot))
                       (equal (s03-physical-final-normalization-word ,col prior) (loghead 16 ,activation))
                       (s03-tied-logit-pipeline-matches-p prior ,age ,@args))
           (s03-tied-logit-pipeline-matches-p ,source-next ,next-age ,@next-args))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance acl2::s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance acl2::s03-the-trained-reference-mac-coefficient-does-not-depend-on-scratch-or-tape
                                   (acl2::rom ,rom) (acl2::row ,row) (acl2::column ,col) (acl2::ram ,ram) (acl2::tape ,tape))
                        (:instance stories260k-fit03-the-released-tied-mac-fetch-installs-the-physical-inputs-and-trained-coefficient
                                   (pins pin) (row ,row) (col ,col))
                        (:instance stories260k-fit03-the-released-tied-mac-propagates-its-exact-pipeline-words-each-interior-clock
                                   (pins pin) (common ,common) (age ,age) (row ,row) (col ,col)
                                   (dot ,(car args)) (coefficient ,(cadr args)) (activation ,(caddr args)))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                        ,@(loop$ for pair in (list (list 40 dot) (list 10 weight) (list 16 activation)) collect
                            (let ((size (car pair)) (value (cadr pair)))
                            `(:instance bitops::unsigned-byte-p-of-loghead
                                        (bitops::size ,size) (bitops::size1 ,size) (bitops::i ,value)))))
                  :in-theory (union-theories '(s03-the-start-of-a-new-mac-slot-has-not-yet-fetched-its-operands
                                               s03-trained-work-edge (:e <) (:e nfix) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :cases ((equal ,age 7) (equal ,age 0))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-related-mac-pipeline-retirement-produces-the-exact-signed-reference-integer
         (let ((value (+ ,dot (* ,weight ,activation)))
               (raw (s03-head-contact "result" ,pre))
               (saved-mac (nth 7 (s03-physical-head-mac-registers prior))))
           (implies (and ,@conditions (equal ,age 7)
                         (signed-byte-p 40 ,dot) (signed-byte-p 10 ,weight) (signed-byte-p 16 ,activation)
                         (acl2::s03-reference-head-partial-dot-fits-p ,col ,dot) (< ,col 64)
                         (s03-tied-logit-pipeline-matches-p prior ,age ,@args))
             (and (unsigned-byte-p 64 saved-mac) (integerp raw)
                  (signed-byte-p 40 value) (equal (ifix value) value)
                  (equal (s260-pin-word raw 40 t) value)
                  (equal (loghead 40 saved-mac) (loghead 40 value)))))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance acl2::s03-a-tied-reference-mac-advances-the-partial-dot-bound-without-forty-bit-overflow
                                   (acl2::column ,col) (acl2::dot ,dot) (acl2::weight ,weight) (acl2::activation ,activation))
                        (:instance stories260k-fit03-the-held-pipeline-value-is-the-exact-observed-signed-retirement-and-score-word
                                   (pins pin) (common ,common) (row ,row) (col ,col)
                                   (dot ,(car args)) (coefficient ,(cadr args)) (activation ,(caddr args)))
                        (:instance s03-the-sixty-four-bit-physical-mac-word-is-defined
                                   (raw (s03-head-contact "result" ,pre)))
                        (:instance s03-the-signed-forty-bit-mac-result-is-already-an-integer
                                   (word (+ ,dot (* ,weight ,activation))))
                        ,@(loop$ for pair in (list (list 40 dot) (list 10 weight) (list 16 activation)) append
                            (let ((size (car pair)) (value (cadr pair)))
                            `((:instance bitops::unsigned-byte-p-of-loghead
                                         (bitops::size ,size) (bitops::size1 ,size) (bitops::i ,value))
                              (:instance bitops::cancel-loghead-under-logext
                                         (bitops::m ,size) (bitops::n ,size) (bitops::x ,value))))))
                  :in-theory (union-theories '(acl2::logext-identity (:e posp) (:e <) (:e nfix) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
