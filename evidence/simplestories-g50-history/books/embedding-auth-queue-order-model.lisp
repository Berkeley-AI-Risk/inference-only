(in-package "SV")

(include-book "embedding-auth-queue-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-service-queue-advance (width pointer amount)
  (loghead width (+ pointer amount)))

(defun fq468-service-queue-shape (width count write-pointer read-pointer)
  (and (unsigned-byte-p (1+ width) count) (<= count (expt 2 width))
       (unsigned-byte-p width write-pointer)
       (unsigned-byte-p width read-pointer)
       (equal write-pointer (fq468-service-queue-advance width read-pointer count))))

(defun fq468-service-queue-legal-transfer (width count push pop)
  (and (unsigned-byte-p 1 push)
       (unsigned-byte-p 1 pop)
       (implies (equal push 1) (< count (expt 2 width)))
       (implies (equal pop 1) (< 0 count))))

; The data words can be four-valued. These lemmas describe the locations
; whose cells are occupied before and after a transfer, independent of data.
(defmacro fq468-prove-service-ring-positions (name width)
  `(fgl::def-fgl-thm ,name
     :hyp (and (fq468-service-queue-shape ,width count wr rd)
               (fq468-service-queue-legal-transfer ,width count push pop)
               (unsigned-byte-p ,width rank))
     :concl
     (let* ((retained (- count pop))
            (next-count (+ retained push))
            (next-wr (fq468-service-queue-advance ,width wr push))
            (next-rd (fq468-service-queue-advance ,width rd pop))
            (after (fq468-service-queue-advance ,width next-rd rank)))
       (and (fq468-service-queue-shape ,width next-count next-wr next-rd)
            (implies (< rank retained)
                     (and (equal after (fq468-service-queue-advance ,width rd (+ pop rank)))
                          (implies (equal push 1) (not (equal after wr)))))
            (implies (equal push 1)
                     (equal (fq468-service-queue-advance ,width next-rd retained) wr))))
     :rule-classes nil))

(fq468-prove-service-ring-positions fq468-auth-request-ring-preserves-retained-positions 6)
(fq468-prove-service-ring-positions fq468-auth-response-ring-preserves-retained-positions 5)
