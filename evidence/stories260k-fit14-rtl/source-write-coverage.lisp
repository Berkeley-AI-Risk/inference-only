(in-package "SV")
(include-book "source-observed-accesses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-memory" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-internal-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The elaborated source supplies an independent declaration inventory.
; Scratch and ROM arrays have unpacked dimensions. The authenticated
; Gowin models declare their memory contents as packed ram_MEM vectors.
(defun s260-memory-declaration-keys (decls path)
  (if (endp decls)
      nil
    (b* ((decl (car decls))
         (name (vl::vl-vardecl->name decl))
         (rest (s260-memory-declaration-keys (cdr decls) path)))
      (if (or (vl::vl-datatype->udims (vl::vl-vardecl->type decl))
              (equal name "ram_MEM"))
          (cons (make-svar :name (append path name) :delay 1) rest)
        rest))))

(mutual-recursion
 (defun s260-memory-keys-in-scope (scope path modules)
   (declare (xargs :mode :program))
   (append (s260-memory-declaration-keys (vl::vl-genblob->vardecls scope) path)
           (s260-memory-keys-in-instances (vl::vl-genblob->modinsts scope) path modules)
           (s260-memory-keys-in-generates (vl::vl-genblob->generates scope) path modules)))
 (defun s260-memory-keys-in-instances (instances path modules)
   (declare (xargs :mode :program))
   (if (endp instances)
       nil
     (b* ((inst (car instances))
          (name (vl::vl-modinst->instname inst))
          (mod (vl::vl-find-module (vl::vl-modinst->modname inst) modules))
          ((unless (and name mod (not (vl::vl-modinst->range inst))))
           (list (list :unresolved-memory-instance path name))))
       (append (s260-memory-keys-in-scope
                (vl::vl-module->genblob mod) (append path (list name)) modules)
               (s260-memory-keys-in-instances (cdr instances) path modules)))))
 (defun s260-memory-keys-in-blocks (blocks path modules)
   (declare (xargs :mode :program))
   (if (endp blocks)
       nil
     (b* (((vl::vl-genblock block) (car blocks))
          (scope (vl::vl-sort-genelements block.elems
                                          :scopetype :vl-genblock :id block.name)))
       (append (s260-memory-keys-in-scope scope (append path (list block.name)) modules)
               (s260-memory-keys-in-blocks (cdr blocks) path modules)))))
 (defun s260-memory-keys-in-generates (generates path modules)
   (declare (xargs :mode :program))
   (if (endp generates)
       nil
     (let ((x (car generates)))
       (append
        (vl::vl-genelement-case x
          :vl-genbegin (s260-memory-keys-in-blocks (list x.block) path modules)
          :vl-genarray (s260-memory-keys-in-blocks x.blocks
                                                  (append path (list x.name)) modules)
          :otherwise (list (list :unresolved-memory-generate path)))
        (s260-memory-keys-in-generates (cdr generates) path modules))))))

(defun s260-collect-memory-declarations (state)
  (declare (xargs :stobjs state :mode :program))
  (b* (((mv (vl::vl-loadresult src) state) (vl::vl-load *s260-source-loadconfig*))
       ((mv err board good bad)
        (vl::vl-design->sv-design "stories260k_board" src.design (vl::make-vl-simpconfig)))
       (boundary (cdr (assoc-equal "stories260k_boundary" (design->modalist board))))
       (service (cdr (assoc-equal "service" (module->insts boundary))))
       (modules (vl::vl-design->mods good))
       (service-mod (and (stringp service) (vl::vl-find-module service modules)))
       ((when (or err (vl::vl-design->mods bad) (not service-mod)))
        (er soft 's260-collect-memory-declarations "Cannot elaborate service memory declarations."))
       (keys (s260-memory-keys-in-scope (vl::vl-module->genblob service-mod) nil modules))
       ((unless (and (svarlist-p keys) (no-duplicatesp-equal keys)))
        (er soft 's260-collect-memory-declarations "Invalid memory declaration paths: ~x0." keys)))
    (value `(defconst *s260-declared-memory-keys* ',keys))))

(make-event (s260-collect-memory-declarations state))

; The compiler also saves samples of fixed ROM inputs in delay slots.
; A sample whose entire next expression depends only on its corresponding
; fixed input is not mutable service storage.
(defun s260-mutable-memory-keys (declared next fixed)
  (if (endp declared)
      nil
    (b* ((key (car declared))
         (rhs (svex-lookup key next))
         (input (make-svar :name (svar->name key)))
         (rest (s260-mutable-memory-keys (cdr declared) next fixed)))
      (if (and rhs (not (and (member-equal input fixed)
                             (equal (svex-vars rhs) (list input)))))
          (cons key rest)
        rest))))

; Inventory indexed writes by walking the compiled next-state equations.
; PARTINST at a runtime offset is how the translator installs a word or
; bit into the packed state of a scratch RAM or Gowin RAM model.
(defines s260-indexed-write-p
  :verify-guards nil
  (define s260-indexed-write-p ((expr svex-p))
    :measure (svex-count expr)
    (svex-case expr
      :call (and (consp expr.args)
                 (or (and (eq expr.fn 'partinst)
                          (consp (svex-vars (car expr.args))))
                     (s260-indexed-write-list-p expr.args)))
      :otherwise nil))
  (define s260-indexed-write-list-p ((exprs svexlist-p))
    :measure (svexlist-count exprs)
    (and (consp exprs)
         (or (s260-indexed-write-p (car exprs))
             (s260-indexed-write-list-p (cdr exprs)))))
  ///
  (verify-guards s260-indexed-write-p))

(local (memoize 's260-indexed-write-p))

(defun s260-indexed-memory-keys (declared next)
  (if (endp declared)
      nil
    (let ((rhs (svex-lookup (car declared) next))
          (rest (s260-indexed-memory-keys (cdr declared) next)))
      (if (and rhs (s260-indexed-write-p rhs))
          (cons (car declared) rest)
        rest))))

; Derive the observation side from the banks used by
; S260-SOURCE-ACCESS-ROWS. Each entry pairs the saved memory state
; with its sampled write-enable, address, and data contacts.
(defun s260-observed-scratch-write-ports (banks)
  (if (endp banks)
      nil
    (b* (((list bank & enable stored &) (car banks))
         (rest (s260-observed-scratch-write-ports (cdr banks)))
         ((when (or stored (member-eq bank '(:kc :vc)))) rest)
         (name (acl2::string-downcase (symbol-name bank)))
         (addr (caddr (assoc-eq bank *s14-bank-address-ports*))))
      (acons (s260-array-memory-key name)
             (s260-child-paths '("core") (list enable addr "result"))
             rest))))

(defun s260-ram-write-ports (memories enables addresses data)
  (if (endp memories)
      nil
    (acons (make-svar :name (car memories) :delay 1)
           (list (car enables) (car addresses) (car data))
           (s260-ram-write-ports (cdr memories) (cdr enables)
                                 (cdr addresses) (cdr data)))))

(defund s260-observed-memory-write-ports ()
  (append (s260-observed-scratch-write-ports *s14-model-banks*)
          (s260-ram-write-ports
           (s260-all-bank-ports '("ram_MEM")) (s260-all-bank-ports '("CEA"))
           (s260-all-bank-ports '("ADA")) (s260-all-bank-ports '("DI")))
          (s260-ram-write-ports
           '(("tape_ram" . "ram_MEM")) '(("tape_ram" . "CEA"))
           '(("tape_ram" . "ADA")) '(("tape_ram" . "DI")))))

(defun s260-write-contacts (ports)
  (if (endp ports)
      nil
    (append (cdar ports) (s260-write-contacts (cdr ports)))))

(defthm stories260k-rtl-all-mutable-memory-writes-have-observed-ports
  (let ((ports (s260-observed-memory-write-ports))
        (next (car (s260-machine)))
        (fixed (s260-path-keys *s260-fixed-input-paths*))
        (contacts (svex-alist-keys (s260-instrumented-ports))))
    (and (equal (len ports) 79)
         (no-duplicatesp-equal (strip-cars ports))
         (set-equiv (s260-mutable-memory-keys *s260-declared-memory-keys* next fixed)
                    (strip-cars ports))
         (set-equiv (s260-indexed-memory-keys *s260-declared-memory-keys* next)
                    (strip-cars ports))
         (subsetp-equal (s260-path-keys (s260-write-contacts ports)) contacts)))
  :hints (("Goal" :in-theory
           (union-theories
            '((:e s260-observed-memory-write-ports) (:e s260-machine)
              (:e s260-indexed-memory-keys) (:e s260-mutable-memory-keys)
              (:e s260-instrumented-ports) (:e s260-write-contacts)
              (:e svex-alist-keys) (:e s260-path-keys)
              (:e len) (:e no-duplicatesp-equal) (:e strip-cars)
              (:e set-equiv) (:e subsetp-equal) (:e car) (:e cdr))
            (theory 'minimal-theory))))
  :rule-classes nil)
