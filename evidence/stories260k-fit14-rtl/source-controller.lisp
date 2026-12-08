(in-package "SV")
(include-book "source-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "controller/controller" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defconst *s260-cursor-input-paths* (s260-child-paths '("core") *s14-cursor-inputs*))
(defconst *s260-cursor-output-paths*
  (s260-child-paths '("core") '("live" "issue" "store" "tape_read" "done" "bad_issue" "bad_result")))
(defconst *s260-cursor-state-paths* (s260-child-paths '("core") (strip-cars *s14-cursor-fields*)))

(defund s260-cursor-locals () *s14-cursor-inputs*)
(defund s260-cursor-inputs () *s260-cursor-input-paths*)
(defund s260-cursor-outputs (post) (if post *s260-cursor-state-paths* *s260-cursor-output-paths*))
(defund s260-cursor-expressions (post) (if post *s14-cursor-registers* *s14-cursor-observed*))

(defthmd s260-checked-controller-advance
  (s260-projected-successor-okp (s260-cursor-outputs t) (s260-cursor-inputs)
      (s260-cursor-locals) (s260-cursor-expressions t) (cadr (s260-machine)) (car (s260-machine)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr)
                (:e s260-cursor-outputs) (:e s260-cursor-inputs) (:e s260-cursor-locals)
                (:e s260-cursor-expressions) (:e s260-projected-successor-okp))
                (theory 'minimal-theory)))))
(defthmd s260-whole-controller-advance
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-port-values (s260-cursor-outputs t) (mv-nth 2 edge))
             (svexlist-eval (s260-cursor-expressions t)
               (pairlis$ (s260-cursor-locals) (s260-port-values (s260-cursor-inputs) (mv-nth 1 edge)))))))
  :hints (("Goal" :use (s260-checked-controller-advance
                   (:instance s260-clocked-register-ports (outputs (s260-cursor-outputs t))
                     (inputs (s260-cursor-inputs)) (locals (s260-cursor-locals))
                     (exprs (s260-cursor-expressions t))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-checked-controller-controls
  (s260-projected-circuit-okp (s260-cursor-outputs nil) (s260-cursor-inputs)
      (s260-cursor-locals) (s260-cursor-expressions nil) (cadr (s260-machine)) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-machine) (:e car) (:e cdr)
                (:e s260-cursor-outputs) (:e s260-cursor-inputs) (:e s260-cursor-locals)
                (:e s260-cursor-expressions) (:e s260-projected-circuit-okp))
                (theory 'minimal-theory)))))
(defthmd s260-whole-controller-controls
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((edge (s260-service-rise prior pins fixed)))
      (equal (s260-port-values (s260-cursor-outputs nil) (mv-nth 1 edge))
             (svexlist-eval (s260-cursor-expressions nil)
               (pairlis$ (s260-cursor-locals) (s260-port-values (s260-cursor-inputs) (mv-nth 1 edge)))))))
  :hints (("Goal" :use (s260-checked-controller-controls
                   (:instance s260-clocked-combinational-ports (outputs (s260-cursor-outputs nil))
                     (inputs (s260-cursor-inputs)) (locals (s260-cursor-locals))
                     (exprs (s260-cursor-expressions nil))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-service-core-advances-the-lowered-instruction-cursor
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
    (b* (((mv & pre post) (s260-service-rise prior pins fixed))
         (env (pairlis$ (s260-cursor-locals) (s260-port-values (s260-cursor-inputs) pre))))
      (and (equal (s260-port-values (s260-cursor-outputs nil) pre)
                  (svexlist-eval (s260-cursor-expressions nil) env))
           (equal (s260-port-values (s260-cursor-outputs t) post)
                  (svexlist-eval (s260-cursor-expressions t) env)))))
  :hints (("Goal" :use (s260-whole-controller-advance s260-whole-controller-controls)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defconst *s260-cursor-widths* '(1 1 8 7 10 10 10 3 7 7 1 1 1 7 7 4 8 1 10 10 10 1 1 1 1 1 1 1 1 1))

(defund s260-decoded-controller-step (vals)
  (b* (((list busy fault pc age i j k ell pos limit
              rst clear start first last op first-pc lastp ni nj
              nk dr dv df rr rv rf ev ef erange) vals))
    (s14-control-expected (list busy fault pc age i j k ell pos limit)
                          rst clear start first last op first-pc lastp ni nj
                          nk dr dv df rr rv rf ev ef erange)))

(local (defthmd s260-bitp-is-one-bit-field
  (equal (bitp x) (unsigned-byte-p 1 x))
  :hints (("Goal" :in-theory (enable bitp unsigned-byte-p integer-range-p)))))
(defthmd s260-controller-on-binary-tuple
  (let ((vals (list busy fault pc age i j k ell pos limit
                    rst clear start first last op first-pc lastp ni nj
                    nk dr dv df rr rv rf ev ef erange)))
    (implies (s260-binary-fields-p *s260-cursor-widths* vals)
      (let ((env (pairlis$ (s260-cursor-locals) vals)))
        (equal (list (svexlist-eval (s260-cursor-expressions nil) env)
                     (svexlist-eval (s260-cursor-expressions t) env))
               (s260-decoded-controller-step vals)))))
  :hints (("Goal" :use (s14-actual-cursor-advance-and-handshake)
           :in-theory (union-theories '(s260-binary-fields-p s260-decoded-controller-step
                (:e s260-cursor-locals) (:e s260-cursor-expressions)
                s260-bitp-is-one-bit-field car-cons cdr-cons
                binary-append endp (:e endp) (:e atom) (:e consp) (:e null))
                (theory 'minimal-theory)))))
(defthmd s260-controller-on-binary-fields
  (implies (s260-binary-fields-p *s260-cursor-widths* vals)
    (let ((env (pairlis$ (s260-cursor-locals) vals)))
      (equal (list (svexlist-eval (s260-cursor-expressions nil) env)
                   (svexlist-eval (s260-cursor-expressions t) env))
             (s260-decoded-controller-step vals))))
  :hints (("Goal" :use ((:instance s260-controller-on-binary-tuple
                 (busy (nth 0 vals)) (fault (nth 1 vals)) (pc (nth 2 vals))
                 (age (nth 3 vals)) (i (nth 4 vals)) (j (nth 5 vals))
                 (k (nth 6 vals)) (ell (nth 7 vals)) (pos (nth 8 vals))
                 (limit (nth 9 vals)) (rst (nth 10 vals)) (clear (nth 11 vals))
                 (start (nth 12 vals)) (first (nth 13 vals)) (last (nth 14 vals))
                 (op (nth 15 vals)) (first-pc (nth 16 vals)) (lastp (nth 17 vals))
                 (ni (nth 18 vals)) (nj (nth 19 vals)) (nk (nth 20 vals))
                 (dr (nth 21 vals)) (dv (nth 22 vals)) (df (nth 23 vals))
                 (rr (nth 24 vals)) (rv (nth 25 vals)) (rf (nth 26 vals))
                 (ev (nth 27 vals)) (ef (nth 28 vals)) (erange (nth 29 vals))))
           :in-theory (union-theories '(s260-binary-fields-p nth (:e zp) (:e binary-+)
                      car-cons cdr-cons acl2::car-cdr-elim endp (:e endp) (:e null))
                     (theory 'minimal-theory)))))

(defthm stories260k-rtl-instruction-controls-and-next-cursor-follow-the-decoded-step
  (b* (((mv & pre post) (s260-service-rise prior pins fixed))
       (vals (s260-port-values (s260-cursor-inputs) pre)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (s260-binary-fields-p *s260-cursor-widths* vals))
      (equal (list (s260-port-values (s260-cursor-outputs nil) pre)
                   (s260-port-values (s260-cursor-outputs t) post))
             (s260-decoded-controller-step vals))))
  :hints (("Goal" :use (stories260k-rtl-service-core-advances-the-lowered-instruction-cursor
                  (:instance s260-controller-on-binary-fields
                    (vals (s260-port-values (s260-cursor-inputs)
                             (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
