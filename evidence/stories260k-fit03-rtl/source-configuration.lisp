(in-package "SV")
(include-book "source-service-machine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/env-ops" :dir :system)

(defun s03-cache-plane-config-paths (planes bank half)
  (if (zp planes) nil
    (let ((parent (list "core" bank half "plane" (1- planes) "cell_ram")))
      (cons (append parent "bit_width_a0")
        (cons (append parent "bit_width_a1")
          (cons (append parent "bit_width_d0")
                (s03-cache-plane-config-paths (1- planes) bank half)))))))

(defconst *s03-common-fixed-paths*
  (append '(("core" . "weight_rom")
            ("core" "exponential" . "endpoint_value")
            ("core" "exponential" . "value_mem")
            ("core" "rotary_rom" . "awidth")
            ("core" "rotary_rom" . "ram_MEM")
            ("tape_ram" . "bit_width_a0") ("tape_ram" . "bit_width_a1")
            ("tape_ram" . "bit_width_d0") ("tape_ram" . "bit_width_d1"))
          (s03-cache-plane-config-paths 16 "kc_mem_bank" 0)
          (s03-cache-plane-config-paths 16 "kc_mem_bank" 1)
          (s03-cache-plane-config-paths 16 "vc_mem_bank" 0)
          (s03-cache-plane-config-paths 16 "vc_mem_bank" 1)))

(defun s03-config-path-keys (paths)
  (if (endp paths) nil
    (cons (make-svar :name (car paths)) (s03-config-path-keys (cdr paths)))))

(defconst *s03-common-config-keys* (s03-config-path-keys *s03-common-fixed-paths*))
(defconst *s03-sampler-rom-key* (make-svar :name '("sampler" . "exp_rom")))
(defconst *s03-fixed-config-keys* (cons *s03-sampler-rom-key* *s03-common-config-keys*))
(defconst *s03-io-keys* (s03-config-path-keys '("clk" "rst_n" "uart_rx")))

(defthm stories260k-fit03-source-exact-external-input-inventory
  (and (equal (len *s03-common-config-keys*) 201)
       (no-duplicatesp-equal *s03-fixed-config-keys*)
       (not (intersectp-equal *s03-fixed-config-keys* *s03-io-keys*))
       (not (intersectp-equal *s03-fixed-config-keys* (svex-alist-keys (car *s03-machine*))))
       (set-equiv (caddr *s03-machine*) (append *s03-io-keys* *s03-fixed-config-keys*)))
  :rule-classes nil)

; Aside from the sampler ROM, the configuration values enter at the same
; named paths as in fit14. Constrain the configuration to these keys so no
; value provided by the caller can replace a pin or a clocked register.
(defun s03-source-config (common)
  (acons *s03-sampler-rom-key* acl2::*s03-packed-sampling-image*
         (svex-env-extract *s03-common-config-keys* common)))

(defthm stories260k-fit03-source-sampler-rom-input-is-fixed
  (equal (svex-env-lookup *s03-sampler-rom-key* (s03-source-config common))
         acl2::*s03-packed-sampling-image*)
  :hints (("Goal" :in-theory (enable svex-env-lookup)))
  :rule-classes nil)

(defun s03-source-configured-trace (prior history common)
  (s03-service-trace prior history (s03-source-config common)))
