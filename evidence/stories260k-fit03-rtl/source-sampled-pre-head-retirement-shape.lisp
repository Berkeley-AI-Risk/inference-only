(in-package "SV")
(include-book "source-sampled-pre-head-retirement-coordinates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-pre-head-retirement-cursor-p (cursor limit)
  (and (equal (car cursor) 1)
       (equal (cadr cursor) 0)
       (unsigned-byte-p 8 (caddr cursor))
       (<= (caddr cursor) 98)
       (equal (cadddr cursor) 0)
       (equal (nth 9 cursor) limit)
       (implies (equal (caddr cursor) 98)
         (equal cursor (list 1 0 98 0 0 0 0 0 limit limit)))))

(local (defthmd s03-the-arithmetic-frame-source-successor-is-the-trained-work-edge
  (equal (car (s03-sampled-hold-frame-step pin frame))
         (mv-nth 0 (s03-trained-work-edge (car frame) pin)))
  :hints (("Goal"
           :use s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
           :in-theory (union-theories '(car-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-actual-quiet-retirement-clock-advances-the-saved-source-cursor-to-intake-or-head
  (b* (((list prior) frame)
       (common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s14-progress-domain cursor) (< pc 98) (equal age last-age)
                  (equal (car pin) 1) (bitp (cadr pin))
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (s03-pre-head-retirement-cursor-p
        (s03-pre-head-saved-cursor (car (s03-sampled-hold-frame-step pin frame))) limit)))
  :hints (("Goal"
           :use (s03-the-arithmetic-frame-source-successor-is-the-trained-work-edge
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (prior (car frame)) (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (prior (car frame)) (pins pin) (common (s260-source-configuration)))
                 stories260k-fit03-a-quiet-pre-head-retirement-advances-to-an-intake-or-the-head-boundary)
           :in-theory (union-theories '(s03-pre-head-retirement-cursor-p s03-trained-work-edge
                                        car-cons cdr-cons nth (:e zp) (:e binary-+) (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
