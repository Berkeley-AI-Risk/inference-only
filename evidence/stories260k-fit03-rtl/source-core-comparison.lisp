(in-package "SV")
(include-book "fit03-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-fit14-file-paths (files)
  (if (endp files) nil
    (if (equal (car files) "hdl/sampler.sv")
        (s03-fit14-file-paths (cdr files))
      (cons (concatenate 'string "fit14-hdl/" (subseq (car files) 4 nil))
            (s03-fit14-file-paths (cdr files))))))

(defconst *s03-fit14-loadconfig*
  (vl::change-vl-loadconfig *s03-source-loadconfig*
    :start-files (s03-fit14-file-paths (vl::vl-loadconfig->start-files *s03-source-loadconfig*))
    :search-path '("fit14-hdl") :include-dirs '("fit14-hdl")))

(defun s03-core-module (board)
  (let* ((mods (design->modalist board))
         (top (cdr (assoc-equal (design->top board) mods)))
         (boundary (s03-source-child "chip" top mods))
         (service (s03-source-child "service" boundary mods)))
    (s03-source-child "core" service mods)))

(defun s03-unshared-core-drivers (assignments other)
  (if (endp assignments) nil
    (if (equal (car assignments) (assoc-equal (caar assignments) other))
        (s03-unshared-core-drivers (cdr assignments) other)
      (cons (caar assignments) (s03-unshared-core-drivers (cdr assignments) other)))))

(defconst *s03-core-changed-register-fields*
  '(("busy" 1) ("pc" 8) ("pos" 7) ("ell" 3)))

(defun s03-core-comparison-event (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv (vl::vl-loadresult sampled-src) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv (vl::vl-loadresult greedy-src) state) (vl::vl-load *s03-fit14-loadconfig*))
       ((mv sampled-error sampled & sampled-bad)
        (vl::vl-design->sv-design "stories260k_board" sampled-src.design (vl::make-vl-simpconfig)))
       ((mv greedy-error greedy & greedy-bad)
        (vl::vl-design->sv-design "stories260k_board" greedy-src.design (vl::make-vl-simpconfig)))
       ((when (or sampled-error greedy-error (vl::vl-design->mods sampled-bad)
                  (vl::vl-design->mods greedy-bad)))
        (er soft 's03-core-comparison-event "Could not elaborate both staged core designs."))
       (fit03 (s03-core-module sampled))
       (fit14 (s03-core-module greedy))
       (sampled-assigns (module->assigns fit03))
       (greedy-assigns (module->assigns fit14))
       ((unless (and fit03 fit14
                     (no-duplicatesp-equal (strip-cars sampled-assigns))
                     (no-duplicatesp-equal (strip-cars greedy-assigns))))
        (er soft 's03-core-comparison-event "Incomplete or ambiguous source-driver inventory."))
       (sampled-only (s03-unshared-core-drivers sampled-assigns greedy-assigns))
       (greedy-only (s03-unshared-core-drivers greedy-assigns sampled-assigns))
       (sampled-aliases (module->aliaspairs fit03))
       (greedy-aliases (module->aliaspairs fit14))
       (extra-sampled (set-difference-equal sampled-aliases greedy-aliases))
       (extra-greedy (set-difference-equal greedy-aliases sampled-aliases))
       (same-instances (set-equiv (module->insts fit03) (module->insts fit14)))
       (sampled-control (s14-module-equations *s03-core-changed-register-fields* fit03))
       (greedy-control (s14-module-equations *s03-core-changed-register-fields* fit14))
       (- (cw "Fit03 changed register input variables: ~x0.~%" (svexlist-vars sampled-control)))
       (- (cw "Fit03 driver differences: ~x0, alias differences: ~x1~%" sampled-only extra-sampled))
       (- (cw "Fit14 driver differences: ~x0, alias differences: ~x1. Same instances: ~x2.~%"
              greedy-only extra-greedy same-instances)))
    (value `(progn
              (defconst *s03-core-comparison* '(,sampled-only ,greedy-only
                                                ,extra-sampled ,extra-greedy ,same-instances))
              (defconst *s03-fit03-control-equations* ',sampled-control)
              (defconst *s03-fit14-control-equations* ',greedy-control)))))

(make-event (s03-core-comparison-event state))

(defthm stories260k-fit03-source-core-driver-difference-inventory
  (equal *s03-core-comparison*
         '((("busy") ((8 . "pc")) ((7 . "pos")) ((3 . "ell"))
            ((40 . "score")) ((9 . "score_index")) ("score_write"))
           (("busy") ((8 . "pc")) ((7 . "pos")) ((3 . "ell"))
            ("done") ((9 . "winner")))
           nil nil t))
  :rule-classes nil)
