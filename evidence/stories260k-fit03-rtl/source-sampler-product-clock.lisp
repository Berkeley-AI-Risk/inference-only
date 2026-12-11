(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-target-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-local-product-outputs* (s03-direct-sampler-phase-written-equations 7))

(defun s03-local-product-data (row selected prefix work draw total index)
  (list (s14-old-pin "row" row) (s14-old-pin "selected" selected) (s14-old-pin "prefix" prefix)
        (s14-old-pin "target_work" work) (s14-old-pin "draw_bits" draw)
        (s14-old-pin "total" total) (s14-old-pin "bit_index" index)))

(local (fgl::def-fgl-thm s03-local-product-outputs-step-the-accumulator-and-start-cdf
  (implies (and (unsigned-byte-p 9 row)
                (unsigned-byte-p 9 selected-upper) (unsigned-byte-p 9 selected-lower)
                (unsigned-byte-p 40 prefix-upper) (unsigned-byte-p 40 prefix-lower)
                (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                (unsigned-byte-p 64 draw) (unsigned-byte-p 6 index))
    (let* ((last (equal index 63))
           (selected (4vec selected-upper selected-lower))
           (prefix (4vec prefix-upper prefix-lower))
           (next-work (ash (+ work (if (logbitp 0 draw) total 0)) -1))
           (next-draw (ash draw -1))
           (next (list (if last 8 7) (if last 0 row) (if last 0 selected) (if last 0 prefix)
                       next-work next-draw (loghead 6 (1+ index)))))
      (equal (svexlist-eval *s03-local-product-outputs*
                            (s03-local-product-data row selected prefix work draw total index))
             next)))
  :rule-classes nil))

(local (defthmd s03-local-product-clock-reads-the-saved-arithmetic-registers
  (svex-envs-agree (svexlist-vars *s03-local-product-outputs*)
    (s03-live-local-clock-environment saved seed index score rom)
    (s03-local-product-data (nth 1 saved) (nth 2 saved) (nth 8 saved) (nth 9 saved)
                            (nth 16 saved) (nth 7 saved) (nth 17 saved)))
  :hints (("Goal"
           :in-theory (enable s03-local-product-data s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth)))))

(defthm stories260k-fit03-local-sampler-product-clock-computes-the-target-and-starts-cdf
  (let* ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
         (row (nth 1 saved)) (selected (nth 2 saved)) (prefix (nth 8 saved))
         (work (nth 9 saved)) (total (nth 7 saved)) (draw (nth 16 saved)) (bit-index (nth 17 saved))
         (last (equal bit-index 63)))
    (implies (and (equal (len saved) 18) (equal (car saved) 7)
                  (unsigned-byte-p 9 row) (4vec-p selected) (4vec-p prefix)
                  (unsigned-byte-p 9 (4vec->upper selected)) (unsigned-byte-p 9 (4vec->lower selected))
                  (unsigned-byte-p 40 (4vec->upper prefix)) (unsigned-byte-p 40 (4vec->lower prefix))
                  (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                  (unsigned-byte-p 64 draw) (unsigned-byte-p 6 bit-index))
      (equal (s03-select-sampler-field-expressions (s03-live-sampler-written-fields 7) *s03-sampler-storage-names* next)
             (list (if last 8 7) (if last 0 row) (if last 0 selected) (if last 0 prefix)
                   (ash (+ work (if (logbitp 0 draw) total 0)) -1) (ash draw -1) (loghead 6 (1+ bit-index))))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 s03-local-product-clock-reads-the-saved-arithmetic-registers
                 (:instance 4vec-elim (x (nth 2 saved)))
                 (:instance 4vec-elim (x (nth 8 saved)))
                 (:instance s03-local-product-outputs-step-the-accumulator-and-start-cdf
                            (row (nth 1 saved))
                            (selected-upper (4vec->upper (nth 2 saved))) (selected-lower (4vec->lower (nth 2 saved)))
                            (prefix-upper (4vec->upper (nth 8 saved))) (prefix-lower (4vec->lower (nth 8 saved)))
                            (work (nth 9 saved)) (total (nth 7 saved)) (draw (nth 16 saved)) (index (nth 17 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-product-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (s03-local-product-data (nth 1 saved) (nth 2 saved) (nth 8 saved) (nth 9 saved)
                                                          (nth 16 saved) (nth 7 saved) (nth 17 saved)))))
           :in-theory (union-theories '((:e s03-live-sampler-written-fields) (:e s03-direct-sampler-phase-written-equations)
                                       (:e svexlist-vars) member-equal (:e equal) (:e consp) (:e not) 4vec-elim)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
