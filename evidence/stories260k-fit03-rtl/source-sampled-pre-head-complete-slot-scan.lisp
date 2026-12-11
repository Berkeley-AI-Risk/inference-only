(in-package "SV")
(include-book "source-sampled-pre-head-marked-cache-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-released-slot-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s03-saved-pre-head-slot-length (source)
  (b* (((list & & pc & & & & & pos &) (s03-pre-head-saved-cursor source)))
    (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 128 8)))

(local (defthmd s03-consuming-a-full-released-slot-leaves-strictly-fewer-pins
  (b* ((count (s03-saved-pre-head-slot-length (car frame)))
       (rom (acl2::stories260k-fixed-rom))
       ((mv slot rest) (acl2::s03-split-released-slot-pins count pins (cadr frame) rom (cadddr frame))))
    (implies (equal (len slot) count)
      (< (len rest) (len pins))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                            (acl2::count (s03-saved-pre-head-slot-length (car frame))) (acl2::pins pins)
                            (acl2::edge (cadr frame)) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::s (cadddr frame))))
           :in-theory (e/d (s03-saved-pre-head-slot-length)
                            (s03-pre-head-saved-cursor s14-progress-decode
                             acl2::s03-split-released-slot-pins acl2::stories260k-fixed-rom
                             s03-sampled-hold-frame-after-pins acl2::s03-sampled-reference-after-pins
                             acl2::s03-reference-service-prefix-is-released-and-uncancelled-p))
           :do-not-induct t))))

; A short or interrupted slot stays in the suffix for the separate
; partial-slot and interruption proofs, even if some of its clocks ran.
(defun s03-scan-complete-released-pre-head-slots (pins frame marks target)
  (declare (xargs :measure (len pins)
                  :hints (("Goal"
                           :use s03-consuming-a-full-released-slot-leaves-strictly-fewer-pins
                           :in-theory (union-theories '(o-p o< o-finp natp (:type-prescription len))
                                                      (theory 'minimal-theory))))))
  (b* ((pc (caddr (s03-pre-head-saved-cursor (car frame))))
       ((unless (< pc target)) (mv nil pins frame marks))
       (count (s03-saved-pre-head-slot-length (car frame)))
       ((mv slot rest) (acl2::s03-split-released-slot-pins
                         count pins (cadr frame) (acl2::stories260k-fixed-rom) (cadddr frame)))
       ((unless (equal (len slot) count)) (mv nil pins frame marks))
       (next-frame (s03-sampled-hold-frame-after-pins slot frame))
       (next-marks (cdr (s03-released-core-history-marks slot frame marks)))
       ((mv used tail final-frame final-marks)
        (s03-scan-complete-released-pre-head-slots rest next-frame next-marks target)))
    (mv (append slot used) tail final-frame final-marks)))
