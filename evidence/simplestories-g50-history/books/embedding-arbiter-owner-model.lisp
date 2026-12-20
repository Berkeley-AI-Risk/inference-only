(in-package "SV")

(include-book "embedding-arbiter-owner-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-owner-slot (read-pointer offset)
  (loghead 4 (+ read-pointer offset)))

(defun fq468-owner-store (owners write-pointer owner)
  (logior (logand owners (lognot (ash 1 write-pointer))) (ash owner write-pointer)))

(defun fq468-owner-ring-ok (count write-pointer read-pointer owners)
  (and (unsigned-byte-p 5 count) (<= count 16)
       (unsigned-byte-p 4 write-pointer) (unsigned-byte-p 4 read-pointer)
       (equal write-pointer (fq468-owner-slot read-pointer count))
       (unsigned-byte-p 16 owners)))

(defun fq468-owner-transfers-ok (count push pop)
  (and (unsigned-byte-p 1 push) (unsigned-byte-p 1 pop)
       (implies (equal push 1) (< count 16))
       (implies (equal pop 1) (< 0 count))))

; Every old live owner except the retired head retains its place in request
; order. The pointer arithmetic is modulo sixteen, including a full ring and
; concurrent retirement and admission.
(fgl::def-fgl-thm fq468-owner-ring-keeps-every-retained-owner-in-order
  (implies (and (fq468-owner-ring-ok count wr rd owners)
                (fq468-owner-transfers-ok count push pop)
                (unsigned-byte-p 1 layer)
                (unsigned-byte-p 4 offset) (< offset (- count pop)))
           (let* ((next-rd (fq468-owner-slot rd pop))
                  (next-owners (if (equal push 1) (fq468-owner-store owners wr layer) owners)))
             (equal (logbitp (fq468-owner-slot next-rd offset) next-owners)
                    (logbitp (fq468-owner-slot rd (+ pop offset)) owners))))
  :rule-classes nil)

(fgl::def-fgl-thm fq468-owner-ring-appends-the-accepted-request-owner
  (implies (and (fq468-owner-ring-ok count wr rd owners)
                (fq468-owner-transfers-ok count 1 pop)
                (unsigned-byte-p 1 layer))
           (equal (logbitp (fq468-owner-slot (fq468-owner-slot rd pop) (- count pop))
                           (fq468-owner-store owners wr layer))
                  (equal layer 1)))
  :rule-classes nil)

(fgl::def-fgl-thm fq468-owner-ring-transition-preserves-the-pointer-shape
  (implies (and (fq468-owner-ring-ok count wr rd owners)
                (fq468-owner-transfers-ok count push pop)
                (unsigned-byte-p 1 layer))
           (fq468-owner-ring-ok
            (+ (- count pop) push)
            (fq468-owner-slot wr push) (fq468-owner-slot rd pop)
            (if (equal push 1) (fq468-owner-store owners wr layer) owners)))
  :rule-classes nil)
