(in-package "SV")
(include-book "source-pre-head-wait-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-ordering-no-wait-row-keeps-no-rows
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles) :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-ordering-one-wait-row-keeps-that-row
  (equal (s260-reorder-source-reads roles (list row)) (list row))
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads s03-ordering-no-wait-row-keeps-no-rows
                              assoc-equal remove1-equal)
           :do-not '(generalize fertilize)))))

(local (defthmd s03-ordering-at-most-one-wait-row-is-the-identity
  (implies (and (true-listp rows) (<= (len rows) 1))
    (equal (s260-reorder-source-reads roles rows) rows))
  :hints (("Goal" :cases ((consp rows))
           :use (s03-ordering-no-wait-row-keeps-no-rows
                 (:instance s03-ordering-one-wait-row-keeps-that-row (row (car rows))))
           :in-theory (disable s260-reorder-source-reads)
           :do-not-induct t))))

(local (defthmd s03-the-measured-wait-gates-produce-only-the-selected-indexed-bank-row
  (implies (and (equal (s260-core-pin "weight_read" pre) (if (equal pc 1) 1 0))
                (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 0)
                (equal (s260-pin '("core" "exponential" . "request_valid_i") pre)
                       (if (member-equal pc '(48 76)) 1 0)))
    (let ((rows (s260-rom-rows pre post)))
      (if (member-equal pc '(1 48 76))
          (equal rows (list (list (if (equal pc 1) :weights :exp) (cadar rows) (caddar rows))))
        (equal rows nil))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane member-equal binary-append
                                        car-cons cdr-cons (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-wait-snapshot-with-only-one-rom-row-saves-it-as-its-complete-read-list
  (let ((rows (s260-rom-rows pre post)))
    (implies (and (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
                  (true-listp rows) (<= (len rows) 1))
      (equal (mv-nth 1 (s03-core-effect-observation pre post owner earlier-reads)) rows)))
  :hints (("Goal"
           :use (s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows
                 (:instance s03-ordering-at-most-one-wait-row-is-the-identity
                            (rows (s260-rom-rows pre post))
                            (roles (and (natp (s260-core-pin "pc" pre))
                                        (cadr (nth (s260-core-pin "pc" pre) *s260-mux-roles*))))))
           :in-theory (union-theories '(s03-core-effect-observation mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observed-edge-read-list-is-the-measured-core-read-list
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (equal (mv-nth 2 (s03-observed-core-edge prior pin owner earlier-reads))
           (mv-nth 1 (s03-core-effect-observation observed-pre observed-post owner earlier-reads))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-observed-core-edge mv-nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (rows '(mv-nth 2 (s03-observed-core-edge prior pin owner earlier-reads))))
    `(defthmd s03-the-released-wait-observer-saves-only-the-physically-selected-indexed-rom-row
       (implies (and (s14-progress-domain (list 1 0 pc 1 i j k ell pos limit))
                     (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 1 i j k ell pos limit))
                     (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0))
         (and (equal ,rows (s260-rom-rows ,observed-pre ,observed-post))
              (if (member-equal pc '(1 48 76))
                  (equal ,rows (list (list (if (equal pc 1) :weights :exp) (cadar ,rows) (caddar ,rows))))
                (equal ,rows nil))))
       :hints (("Goal"
                :use ((:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                                 (common (s260-source-configuration)))
                      s03-the-observed-edge-read-list-is-the-measured-core-read-list
                      (:instance s03-the-released-pre-head-wait-clock-observes-a-weight-read-only-for-embedding
                                 (common (s260-source-configuration)))
                      (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                                 (age 1) (common (s260-source-configuration)))
                      (:instance s03-the-ordered-exponential-observer-reads-the-measured-request-and-index
                                 (env ,env))
                      (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                                 (path '("core" "rotary_rom" . "CE")) (paths *s03-wait-ordinary-enable-paths*) (sample ,observed-pre))
                      (:instance s03-the-measured-wait-gates-produce-only-the-selected-indexed-bank-row
                                 (pre ,observed-pre) (post ,observed-post))
                      (:instance s03-a-wait-snapshot-with-only-one-rom-row-saves-it-as-its-complete-read-list
                                 (pre ,observed-pre) (post ,observed-post)))
                :in-theory (union-theories '((:e member-equal) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
