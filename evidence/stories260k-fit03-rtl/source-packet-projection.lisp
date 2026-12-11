(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-packet-output-paths*
  '("timed_out" "clear" "append_ok" "start" "seed_write" "respond" "response_token" "kind"))

(defconst *s03-packet-input-substitution*
  (pairlis$ *s03-packet-inputs* (s03-service-low-equations *s03-packet-inputs*)))

(defconst *s03-service-packet-outputs*
  (with-fast-alist *s03-packet-input-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-packet-equations* *s03-packet-input-substitution*))))

(defthm stories260k-fit03-source-packet-cut-denotes-the-measured-command-controls
  (equal (svexlist-eval (s03-service-low-equations *s03-packet-output-paths*) env)
         (svexlist-eval *s03-service-packet-outputs* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-low-equations *s03-packet-output-paths*))
                            (ys *s03-service-packet-outputs*)))
           :in-theory (union-theories
                       '((:e s03-service-low-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-packet-update-substitution*
  (let* ((paths (append *s03-packet-inputs* '("pending_seed" "cached"))))
    (pairlis$ paths (s03-service-low-equations paths))))

(defconst *s03-service-packet-register-updates*
  (with-fast-alist *s03-packet-update-substitution*
    (svexlist-rewrite-top (svexlist-compose *s03-parser-register-equations*
                                           *s03-packet-update-substitution*))))

(defthm stories260k-fit03-source-packet-cut-denotes-the-measured-register-updates
  (equal (svexlist-eval (s03-service-high-equations (strip-cars *s03-parser-register-fields*)) env)
         (svexlist-eval *s03-service-packet-register-updates* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-service-high-equations (strip-cars *s03-parser-register-fields*)))
                            (ys *s03-service-packet-register-updates*)))
           :in-theory (union-theories
                       '((:e strip-cars) (:e s03-service-high-equations) (:e s03-four-state-list-equal-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
