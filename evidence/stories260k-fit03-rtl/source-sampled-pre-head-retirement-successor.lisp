(in-package "SV")
(include-book "source-sampled-pre-head-retirement-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-pre-head-plan-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-saved-source-retirement-cursor-is-recovered-from-its-ten-words
  (let ((cursor (s03-pre-head-saved-cursor prior)))
    (implies (s03-pre-head-retirement-cursor-p cursor limit)
      (equal (list 1 0 (caddr cursor) 0 (nth 4 cursor) (nth 5 cursor)
                   (nth 6 cursor) (nth 7 cursor) (nth 8 cursor) limit)
             cursor)))
  :hints (("Goal"
           :use (s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor prior))))
           :in-theory (union-theories '(s03-pre-head-retirement-cursor-p
                                        s03-cursor-in-launch-field-order s03-cursor-in-reference-field-order
                                        nth car-cons cdr-cons (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-matched-source-retirement-before-the-head-keeps-an-active-reference-plan
  (b* (((list prior & & sampled greedy shadow dirty &) frame)
       (cursor (s03-pre-head-saved-cursor prior))
       (pc (caddr cursor)))
    (implies (and (s03-pre-head-retirement-cursor-p cursor limit) (< pc 98)
                  (s03-sampled-pre-head-memory-matches-p prior (acl2::stories260k-fixed-rom)
                                                         sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2))
      (consp (acl2::tp-get :plan sampled))))
  :hints (("Goal"
           :use ((:instance s03-a-saved-source-retirement-cursor-is-recovered-from-its-ten-words
                            (prior (car frame)))
                 (:instance acl2::stories260k-fit03-the-shared-cursor-before-logit-clear-keeps-the-sampled-plan-active
                            (acl2::pc (caddr (s03-pre-head-saved-cursor (car frame)))) (acl2::age 0)
                            (acl2::i (nth 4 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::j (nth 5 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::k (nth 6 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::ell (nth 7 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::pos (nth 8 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::limit limit) (acl2::tail tail)
                            (acl2::sampled (cadddr frame)) (acl2::greedy (car (cddddr frame)))))
           :in-theory (union-theories '(s03-pre-head-retirement-cursor-p s03-sampled-pre-head-memory-matches-p
                                        s03-sampled-source-cursor-aligned-p acl2::s03-sampled-core-fresh-shadow-p
                                        unsigned-byte-p integer-range-p natp (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-matched-retirement-either-restores-the-complete-intake-frame-or-enters-normalized-head-clear
  (b* (((list prior & ghost sampled greedy shadow dirty tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       (cursor (s03-pre-head-saved-cursor prior))
       (pc (caddr cursor)))
    (implies (and (s03-pre-head-retirement-cursor-p cursor limit)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
                  (not (acl2::tp-get :tx sampled))
                  (equal (len tail) 2))
      (if (< pc 98)
          (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
        (equal cursor (list 1 0 98 0 0 0 0 0 limit limit)))))
  :hints (("Goal"
           :use s03-matched-source-retirement-before-the-head-keeps-an-active-reference-plan
           :in-theory (union-theories '(s03-pre-head-retirement-cursor-p s03-sampled-pre-head-memory-matches-p
                                        s03-sampled-source-cursor-aligned-p s03-matched-pre-issue-intake-frame-p
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
