(in-package "SV")
(include-book "source-pre-head-fetch-rom-tape-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/alists/strip-cars" :dir :system))

(local (defthmd s03-an-enabled-or-disabled-read-lane-names-only-its-physical-bank
  (implies (bitp gate)
    (equal (strip-cars (s260-observed-lane gate bank key value))
           (if (equal gate 1) (list bank) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(bitp s260-observed-lane strip-cars endp car-cons cdr-cons
                                        (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-direct-fetch-rom-and-tape-role-list-is-determined-by-their-gates
  (implies (and (equal (s260-pin '("tape_ram" . "CEB") pre) (if tape 1 0))
                (equal (s260-core-pin "weight_read" pre) (if weights 1 0))
                (equal (s260-pin '("core" "rotary_rom" . "CE") pre) (if rotary 1 0))
                (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0))
    (equal (strip-cars (append (s260-tape-row nil pre post) (s260-rom-rows pre post)))
           (append (if tape '(:tape) nil) (if weights '(:weights) nil) (if rotary '(:rotary) nil))))
  :hints (("Goal"
           :cases (tape weights rotary)
           :in-theory (union-theories '(s260-tape-row s260-rom-rows acl2::strip-cars-of-append
                                        s03-an-enabled-or-disabled-read-lane-names-only-its-physical-bank
                                        (:e bitp) (:e equal) (:e not) (:e cons) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-an-age-zero-observation-reports-only-the-requested-rom-or-tape-roles
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (strip-cars (append (s260-tape-row nil observed-pre observed-post)
                                 (s260-rom-rows observed-pre observed-post)))
             (append (if (equal pc 0) '(:tape) nil)
                     (if (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) '(:weights) nil)
                     (if (s03-rotary-site-operand pc) '(:rotary) nil)))))
  :hints (("Goal"
           :use (s03-the-released-age-zero-rom-and-tape-observer-enables-select-only-the-direct-read-sites
                 (:instance s03-the-direct-fetch-rom-and-tape-role-list-is-determined-by-their-gates
                            (tape (equal pc 0)) (weights (member-equal pc '(6 11 15 19 54 63 68 72 85 94)))
                            (rotary (s03-rotary-site-operand pc))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
