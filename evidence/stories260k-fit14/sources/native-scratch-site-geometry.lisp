; Check the canonical logical row and native RAM depth of every scratch
; source and destination for all original PC and loop-counter combinations.
(in-package "SV")

(include-book "native-scratch-defined-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s14-scratch-all-site-operands-legal (args local)
 (if (endp args) t
  (and (or (not (assoc-eq (caar args) acl2::*s14-scratch-layout*))
           (s14-scratch-address-keyp (acl2::tp-address (car args) local)))
       (s14-scratch-all-site-operands-legal (cdr args) local))))

(defun s14-scratch-every-site-key-valid (pc i j k ell pos)
 (let* ((instr (nth pc *s14-pc-insns*)) (local (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
  (s14-scratch-all-site-operands-legal (cdr instr) local)))

(defun s14-scratch-104-geometry-cases (n)
 (if (zp n) nil (let* ((pc (1- n)) (name (acl2::packn-pos (list 's14-scratch-memory-geometry-pc- pc) 's14-scratch-every-site-key-valid)))
 (cons `(local (fgl::def-fgl-thm ,name
      (implies (s14-in-address-domain ,pc i j k ell pos 0 0)
               (s14-scratch-every-site-key-valid ,pc i j k ell pos)) :rule-classes nil))
   (s14-scratch-104-geometry-cases pc)))))

(make-event (cons 'progn (reverse (s14-scratch-104-geometry-cases 104))))

(defun s14-scratch-geometry-range-events (n)
 (if (zp n) nil
  (let* ((pc (1- n)) (name (acl2::packn-pos (list 's14-scratch-geometries-below- n) 's14-scratch-every-site-key-valid))
       (prev (acl2::packn-pos (list 's14-scratch-geometries-below- pc) 's14-scratch-every-site-key-valid))
       (this (acl2::packn-pos (list 's14-scratch-memory-geometry-pc- pc) 's14-scratch-every-site-key-valid)))
  (cons `(local (defthmd ,name
     (implies (and (natp pc) (< pc ,n) (s14-in-address-domain pc i j k ell pos 0 0)) (s14-scratch-every-site-key-valid pc i j k ell pos))
     :hints (("Goal" :cases ((equal pc ,pc)) :use (,this ,@(if (eql pc 0) nil (list prev)))
       :in-theory (union-theories '(natp) (theory 'minimal-theory)) :do-not-induct t))))
   (s14-scratch-geometry-range-events pc)))))

(make-event (cons 'progn (reverse (s14-scratch-geometry-range-events 104))))

(local (defthmd s14-scratch-matched-operand-is-canonical
 (implies (and (s14-scratch-all-site-operands-legal args local) (member-equal arg args)
          (assoc-eq (car arg) acl2::*s14-scratch-layout*))
  (s14-scratch-address-keyp (acl2::tp-address arg local)))
 :hints (("Goal" :induct (len args) :in-theory (e/d (s14-scratch-all-site-operands-legal member-equal)
 (s14-scratch-address-keyp acl2::tp-address))))))

(defthmd s14-all-104-legal-instruction-sites-have-canonical-in-bounds-ordinary-scratch-addresses
 (let* ((ins (nth pc *s14-pc-insns*)) (local (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
 (implies (and (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos 0 0)
    (member-equal arg (cdr ins)) (assoc-eq (car arg) acl2::*s14-scratch-layout*))
  (s14-scratch-address-keyp (acl2::tp-address arg local))))
 :hints (("Goal" :use (s14-scratch-geometries-below-104
     (:instance s14-scratch-matched-operand-is-canonical
         (args (cdr (nth pc *s14-pc-insns*))) (local (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))))
 :in-theory (union-theories '(s14-scratch-every-site-key-valid) (theory 'minimal-theory)) :do-not-induct t)))
