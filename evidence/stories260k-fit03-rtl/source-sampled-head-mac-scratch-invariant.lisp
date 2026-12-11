(in-package "SV")
(include-book "source-sampled-head-related-mac-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-prefix-bound"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-mac-clock-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defun-sk s03-related-head-logit-bank-p (source reference retired)
  (forall probe
    (implies (unsigned-byte-p 9 probe)
      (let ((word (acl2::tp-read (list :logit probe) (acl2::tp-get :ram reference)
                                (acl2::stories260k-fixed-rom) (acl2::tp-get :tape reference))))
        (and (equal (s03-physical-logit-row probe source) (loghead 40 word))
             (acl2::s03-reference-head-partial-dot-fits-p
              (acl2::s03-reference-head-retired-columns retired probe) word))))))

(defun-sk s03-related-head-normalization-bank-p (source reference)
  (forall lane
    (implies (unsigned-byte-p 6 lane)
      (let ((word (acl2::tp-read (list :n lane) (acl2::tp-get :ram reference)
                                (acl2::stories260k-fixed-rom) (acl2::tp-get :tape reference))))
        (and (equal (s03-physical-final-normalization-word lane source) (loghead 16 word))
             (signed-byte-p 16 word))))))

(local (defthmd s03-an-in-range-embedding-coordinate-reads-a-signed-ten-bit-trained-word
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 col))
    (signed-byte-p 10 (acl2::tp-read (list :rom :emb 0 row col) ram (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-trained-weight-coordinate-agrees-with-the-signed-reference-coefficient
                            (bank :emb) (ell 0)))
           :in-theory (union-theories '(s03-trained-weight-coordinate-p unsigned-byte-p integer-range-p natp car-cons cdr-cons
                                        (:e assoc-equal) (:e expt) (:e binary-*) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (source-next '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (ram '(acl2::tp-get :ram reference)) (tape '(acl2::tp-get :tape reference))
       (index '(acl2::tp-get :index reference))
       (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (weight `(acl2::tp-read (list :rom :emb 0 ,row ,col) ,ram ,rom ,tape))
       (dot `(acl2::tp-read (list :logit ,row) ,ram ,rom ,tape))
       (activation `(acl2::tp-read (list :n ,col) ,ram ,rom ,tape))
       (raw `(s03-head-contact "result" ,pre))
       (calc `(+ ,dot (* ,weight ,activation)))
       (retired `(if (equal ,age 7) (1+ ,index) ,index))
       (probe `(s03-related-head-logit-bank-p-witness ,source-next ,reference-next ,retired))
       (lane `(s03-related-head-normalization-bank-p-witness ,source-next ,reference-next))
       (conditions `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                     (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p reference))
                     (s03-related-head-logit-bank-p prior reference ,index)
                     (s03-related-head-normalization-bank-p prior reference))))
    `(progn
       (defthmd stories260k-fit03-related-mac-scratch-supplies-the-exact-signed-reference-operands-and-the-partial-dot-bound
         (implies (and ,@conditions)
           (and (equal (s03-physical-logit-row ,row prior) (loghead 40 ,dot))
                (equal (s03-physical-final-normalization-word ,col prior) (loghead 16 ,activation))
                (signed-byte-p 40 ,dot) (signed-byte-p 10 ,weight) (signed-byte-p 16 ,activation)
                (acl2::s03-reference-head-partial-dot-fits-p ,col ,dot) (< ,col 64)))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance s03-related-head-logit-bank-p-necc (source prior) (retired ,index) (probe ,row))
                        (:instance s03-related-head-normalization-bank-p-necc (source prior) (lane ,col))
                        (:instance s03-an-in-range-embedding-coordinate-reads-a-signed-ten-bit-trained-word
                                   (row ,row) (col ,col) (ram ,ram) (tape ,tape))
                        (:instance acl2::s03-the-reference-head-index-counts-the-retired-columns-at-every-row
                                   (acl2::index ,index) (acl2::probe ,row))
                        (:instance acl2::s03-the-reference-dot-bound-at-any-row-implies-a-signed-forty-bit-word
                                   (acl2::columns (acl2::s03-reference-head-retired-columns ,index ,row)) (acl2::dot ,dot)))
                  :in-theory (union-theories '(s03-released-tied-logit-clock-p acl2::s03-reference-logit-pin-state-p
                                               unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (local (defthmd s03-related-released-mac-scratch-preserves-each-addressed-word-and-bound
         (implies (and ,@conditions (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane)
                       (implies (equal ,age 7)
                         (and (integerp ,raw) (equal (s260-pin-word ,raw 40 t) (ifix ,calc)))))
           (let* ((next-ram (acl2::tp-get :ram ,reference-next))
                  (next-tape (acl2::tp-get :tape ,reference-next))
                  (after-dot (acl2::tp-read (list :logit probe) next-ram ,rom next-tape))
                  (after-n (acl2::tp-read (list :n lane) next-ram ,rom next-tape)))
             (and (equal (s03-physical-logit-row probe ,source-next) (loghead 40 after-dot))
                  (acl2::s03-reference-head-partial-dot-fits-p
                   (acl2::s03-reference-head-retired-columns ,retired probe) after-dot)
                  (equal (s03-physical-final-normalization-word lane ,source-next) (loghead 16 after-n))
                  (signed-byte-p 16 after-n))))
         :hints (("Goal"
                  :use (stories260k-fit03-related-mac-scratch-supplies-the-exact-signed-reference-operands-and-the-partial-dot-bound
                        (:instance s03-related-head-logit-bank-p-necc (source prior) (retired ,index))
                        (:instance s03-related-head-normalization-bank-p-necc (source prior))
                        stories260k-fit03-matching-mac-retirement-preserves-the-physical-and-reference-scratch-words
                        (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference) (acl2::field :tape))
                        (:instance acl2::s03-the-actual-released-reference-mac-clock-updates-only-its-selected-logit-at-retirement
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference)
                                   (acl2::lane lane) (acl2::probe probe))
                        (:instance acl2::s03-each-released-reference-mac-clock-preserves-the-per-row-partial-dot-bound
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference)
                                   (acl2::probe probe)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p
                                               (:e unsigned-byte-p) (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-mac-scratch-banks-stay-related-after-the-matching-retirement
         (implies (and ,@conditions
                       (implies (equal ,age 7)
                         (and (integerp ,raw) (equal (s260-pin-word ,raw 40 t) (ifix ,calc)))))
           (and (s03-related-head-logit-bank-p ,source-next ,reference-next ,retired)
                (s03-related-head-normalization-bank-p ,source-next ,reference-next)))
         :hints (("Goal"
                  :use ((:instance s03-related-released-mac-scratch-preserves-each-addressed-word-and-bound
                                   (probe ,probe) (lane 0))
                        (:instance s03-related-released-mac-scratch-preserves-each-addressed-word-and-bound
                                   (probe 0) (lane ,lane)))
                  :expand ((:free (completed) (s03-related-head-logit-bank-p ,source-next ,reference-next completed))
                           (s03-related-head-normalization-bank-p ,source-next ,reference-next))
                  :in-theory (union-theories '((:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
