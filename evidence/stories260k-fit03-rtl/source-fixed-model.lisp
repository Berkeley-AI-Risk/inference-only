(in-package "SV")
(include-book "source-configuration" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configuration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-common-images"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-core-hierarchy"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-check-common-memory-declarations (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv (vl::vl-loadresult src) state) (vl::vl-load *s03-source-loadconfig*))
       (modules (vl::vl-design->mods src.design))
       (core (vl::vl-find-module "stories260k_core" modules))
       (exp (vl::vl-find-module "board1_fixed_attention_exp_lut_sync" modules))
       (prom (vl::vl-find-module "pROM" modules))
       (cache (vl::vl-find-module "SDPB" modules))
       (tape (vl::vl-find-module "SDPX9B" modules))
       (image-init (vl::vl-module->initials core))
       ((unless (and core exp prom cache tape
                     (equal (len image-init) 1)
                     (s03-readmemh-p (vl::vl-initial->stmt (car image-init)) "weights.hex" "weight_rom")
                     (s260-word-array-p (s260-declaration "weight_rom" (vl::vl-module->vardecls core))
                                        "weight_rom" 10 260031)))
        (er soft 's03-check-common-memory-declarations "Unexpected staged fit03 model declaration."))
       (layout (list (s260-exp-image-layout exp) (s260-configured-prom-width prom)
                     (s260-configured-cache-widths cache) (s260-tape-mode-widths tape))))
    (value `(defconst *s03-common-source-storage-layout* ',layout))))

(make-event (s03-check-common-memory-declarations state))

(defthm stories260k-fit03-source-common-initialized-storage-has-the-fit14-layout
  (and (equal *s03-common-source-storage-layout* *s260-configured-storage*)
       (equal (cdr (assoc-equal "tape_ram" (module->insts *s03-service*)))
              (cdr (assoc-equal "tape_ram" (module->insts *s14-service*))))
       (equal acl2::*s03-source-weights* acl2::*s260-source-weights*)
       (equal acl2::*s03-source-cos* acl2::*s260-source-cos*)
       (equal acl2::*s03-source-sin* acl2::*s260-source-sin*)
       (equal acl2::*s03-source-exp* acl2::*s260-source-exp*))
  :rule-classes nil)

(defund s03-fixed-source-configuration ()
  (s03-source-config (s260-source-configuration)))

(defthm stories260k-fit03-source-configuration-fixes-all-model-and-memory-mode-keys
  (set-equiv (strip-cars (s03-fixed-source-configuration)) *s03-fixed-config-keys*)
  :hints (("Goal" :in-theory (enable s03-fixed-source-configuration)))
  :rule-classes nil)
