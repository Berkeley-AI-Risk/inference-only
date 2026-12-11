(in-package "SV")
(include-book "source-sampled-pre-head-observed-tape-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "../stage-47/reached-embedding-token-entry/reached-embedding-token-entry"
              :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-opening-copy-decodes-to-single-iteration-loop-bounds
  (implies (unsigned-byte-p 7 pos)
    (and (equal (nth 3 (s14-progress-decode 0 pos)) 1)
         (equal (nth 4 (s14-progress-decode 0 pos)) 1)
         (equal (nth 5 (s14-progress-decode 0 pos)) 1)))
  :rule-classes nil))

(local (defthm s03-an-opening-fetch-cursor-ranges-over-positions-with-zero-inner-coordinates
  (implies (s14-progress-domain (list 1 0 0 0 i j k ell pos limit))
    (and (equal i 0) (equal j 0) (equal k 0) (equal ell 0)
         (unsigned-byte-p 7 pos) (natp pos) (natp limit) (<= pos limit)))
  :rule-classes nil
  :hints (("Goal"
           :use (s03-the-opening-copy-decodes-to-single-iteration-loop-bounds)
           :expand ((s14-progress-domain (list 1 0 0 0 i j k ell pos limit)))
           :in-theory (e/d (nth unsigned-byte-p integer-range-p natp)
                           (s14-progress-decode))
           :do-not-induct t))))

(local (defthmd s03-a-reference-tape-position-within-range-selects-a-nine-bit-token
  (implies (and (acl2::m5dp-token-list-p tape) (natp pos) (< pos (len tape)))
    (unsigned-byte-p 9 (nth pos tape)))
  :hints (("Goal" :induct (nth pos tape)
           :in-theory (enable acl2::m5dp-token-list-p nth len)))))

(local (defthmd s03-the-opening-fetch-physical-tape-address-is-the-saved-position
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                         (list 1 0 0 0 0 0 0 0 pos limit))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) '(0 0 1)))
      (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 0 pos))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-position-at-most-the-last-slot-is-strictly-before-the-tape-length
  (implies (and (natp pos) (natp limit) (<= pos limit) (equal count (1+ limit)))
    (< pos count))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))))

(local (defthmd s03-opening-cursor-alignment-puts-the-position-inside-the-logical-tape
  (let ((cursor (list 1 0 0 0 i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor))
      (< pos (len (acl2::tp-get :tape sampled)))))
  :hints (("Goal"
           :use (s03-an-opening-fetch-cursor-ranges-over-positions-with-zero-inner-coordinates
                 (:instance s03-a-position-at-most-the-last-slot-is-strictly-before-the-tape-length
                            (count (len (acl2::tp-get :tape sampled)))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p nth
                                        car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-saved-opening-cursor-is-busy
  (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 0 0 i j k ell pos limit))
    (equal (car (s03-pre-head-saved-cursor prior)) 1))
  :hints (("Goal" :in-theory (union-theories '(car-cons) (theory 'minimal-theory))))))

(defthmd s03-a-released-opening-fetch-observes-the-actual-token-on-the-sampled-reference-tape
  (b* ((rom (acl2::stories260k-fixed-rom))
       (common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 0 0 i j k ell pos limit))
       (tape (acl2::tp-get :tape sampled))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth 0 *s260-mux-roles*))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1) (bitp (cadr pin))
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (acl2::m5dp-token-list-p tape) (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-role-reports-its-reference-argument-p (car roles) (car args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use (s03-an-opening-fetch-cursor-ranges-over-positions-with-zero-inner-coordinates
                 s03-the-saved-opening-cursor-is-busy
                 (:instance s03-opening-cursor-alignment-puts-the-position-inside-the-logical-tape
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-reference-tape-position-within-range-selects-a-nine-bit-token
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (pc 0) (age 0) (common (s260-source-configuration)))
                 (:instance s03-the-opening-fetch-physical-tape-address-is-the-saved-position
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-numbered-sampled-tape-fetch-role-reports-its-measured-reference-token
                            (pins pin)))
           :in-theory (set-difference-theories
                        (union-theories '(car-cons cdr-cons (:e nth) (:e zp) (:e equal) (:e bitp) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
