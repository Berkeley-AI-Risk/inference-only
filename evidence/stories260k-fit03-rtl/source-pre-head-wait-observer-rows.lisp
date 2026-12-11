(in-package "SV")
(include-book "source-pre-head-wait-observer-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-observer-links"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-numbered-wait-clock-rom-gates-select-at-most-one-row
  (implies (and (equal (s260-core-pin "weight_read" pre) (if (equal pc 1) 1 0))
                (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 0)
                (equal (s260-pin '("core" "exponential" . "request_valid_i") pre)
                       (if (member-equal pc '(48 76)) 1 0)))
    (and (<= (len (s260-rom-rows pre post)) 1)
         (true-listp (s260-rom-rows pre post))
         (equal (last (s260-rom-rows pre post)) (s260-rom-rows pre post))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane last len true-listp member-equal
                                        binary-append car-cons cdr-cons endp
                                        (:e equal) (:e consp) (:e binary-+) (:e not) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-measured-wait-age-is-the-fourth-saved-cursor-word
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc 1 i j k ell pos limit))
    (equal (s03-measured-paths *s03-wait-age-paths* pre) '(1)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (rows (s260-rom-rows observed-pre observed-post)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* observed-pre)
           (<= (len rows) 1) (true-listp rows) (equal (last rows) rows))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin))
                 (:instance s03-the-measured-wait-age-is-the-fourth-saved-cursor-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-core-observer-sees-no-ordinary-work-enable-on-an-age-one-clock
                            (env (s03-source-edge-environment prior pin common)))
                 s03-the-released-pre-head-wait-clock-observes-a-weight-read-only-for-embedding
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (age 1))
                 (:instance s03-the-ordered-exponential-observer-reads-the-measured-request-and-index
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "rotary_rom" . "CE")) (paths *s03-wait-ordinary-enable-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair
                                                (s03-source-edge-environment prior pin common)
                                                (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))
                                                (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
                 (:instance s03-the-numbered-wait-clock-rom-gates-select-at-most-one-row
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin common)
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin common)
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin common))))))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
