(in-package "SV")
(include-book "source-sampled-normalization-marked-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-normalization-entry-marks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-exact-final-normalization-entry-length-is-nonzero
  (implies (and (natp pos) (equal (len tape) (1+ pos)))
    (consp tape))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-the-fitted-final-normalization-position-is-natural
  (implies (acl2::m5d-live-coordinate-p 90 0 0 0 0 0 pos pos)
    (natp pos))
  :hints (("Goal" :in-theory (enable acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)))))

(local (defthmd s03-the-aligned-final-normalization-entry-lane-is-the-fresh-reference-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (tape (acl2::tp-get :tape sampled))
       (cursor (list 1 0 90 0 0 0 0 0 pos pos))
       (fresh (acl2::s03-fresh-model-before-final-normalization rom tape))
       (x (acl2::tp-read (list :x lane) fresh rom tape)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2)
                  (subsetp-equal dirty acl2::*m5d-head-writes*)
                  (unsigned-byte-p 6 lane))
      (and (signed-byte-p 16 x)
           (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))))
  :hints (("Goal"
           :use ((:instance m5d-running-hardware-has-the-source-coordinate
                            (pc 90) (age 0) (i 0) (j 0) (k 0) (ell 0) (limit pos))
                 s03-the-fitted-final-normalization-position-is-natural
                 (:instance s03-the-exact-final-normalization-entry-length-is-nonzero
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::stories260k-fit03-the-shadow-at-the-reached-final-normalization-entry-is-the-fresh-reference-activation-state
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::sampled sampled) (acl2::greedy greedy)
                            (acl2::tail tail) (acl2::shadow shadow) (acl2::dirty dirty) (acl2::pos pos))
                 (:instance acl2::stories260k-fit03-the-aligned-sampled-normalization-entry-has-every-activation-mark
                            (acl2::sampled sampled) (acl2::greedy greedy) (acl2::tail tail)
                            (acl2::pos pos) (acl2::marks marks) (acl2::lane lane))
                 (:instance stories260k-fit03-a-marked-physical-final-activation-lane-matches-the-fresh-shadow
                            (tape (acl2::tp-get :tape sampled)) (ram (acl2::tp-get :ram sampled))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-core-fresh-shadow-p acl2::s03-reference-core-matches-p
                                        acl2::s03-reference-core-data acl2::m5d-cache-shadow-p
                                        nth car-cons cdr-cons cons-equal (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-the-reached-physical-final-normalization-entry-has-the-fresh-activation-bank
  (b* ((rom (acl2::stories260k-fixed-rom))
       (tape (acl2::tp-get :tape sampled))
       (cursor (list 1 0 90 0 0 0 0 0 pos pos))
       (fresh (acl2::s03-fresh-model-before-final-normalization rom tape)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2)
                  (subsetp-equal dirty acl2::*m5d-head-writes*))
      (s03-final-normalization-activation-bank-matches-p prior fresh rom tape)))
  :hints (("Goal"
           :use ((:instance s03-the-aligned-final-normalization-entry-lane-is-the-fresh-reference-word
                            (lane (s03-final-normalization-activation-bank-matches-p-witness prior
                                    (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom)
                                       (acl2::tp-get :tape sampled))
                                    (acl2::stories260k-fixed-rom) (acl2::tp-get :tape sampled)))))
           :in-theory (union-theories '(s03-final-normalization-activation-bank-matches-p)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
