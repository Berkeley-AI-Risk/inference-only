(in-package "SV")
(include-book "native-exp-rom-cut" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "exp-binding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-assemble-fitted-exp-word (lanes)
  (if (endp lanes) 0
    (4vec-concat 4 (car lanes) (s14-assemble-fitted-exp-word (cdr lanes)))))

(defun s14-exp-board-lookup-environment (addr)
  (acons "sampled-exp-address" addr (cadddr (s14-machine-tables))))

(defund s14-exp-read-cut-word (addr)
  (let ((env (s14-exp-board-lookup-environment addr)))
   (4vec-concat 31
     (s14-assemble-fitted-exp-word
       (with-fast-alist env (svexlist-eval *s14-fitted-exp-lookup-forms* env))) 0)))

(defund s14-exp-board-lookup-matches-training (addr)
  (equal (s14-exp-read-cut-word addr) (nth addr (exp-words))))

(defun s14-all-exp-board-lookup-addresses-match (n)
  (declare (xargs :hints (("Goal" :in-theory (disable s14-exp-board-lookup-matches-training)))))
  (if (zp n) t
      (and (s14-exp-board-lookup-matches-training (1- n))
           (s14-all-exp-board-lookup-addresses-match (1- n)))))

(assert-event (s14-all-exp-board-lookup-addresses-match 4096))

(local
 (defthmd s14-exp-native-board-word-at
  (implies (and (natp n) (natp addr) (< addr n)
                (s14-all-exp-board-lookup-addresses-match n))
    (s14-exp-board-lookup-matches-training addr))
  :hints (("Goal" :induct (s14-all-exp-board-lookup-addresses-match n)))))

(defthmd s14-every-fitted-exp-lookup-word-is-the-original-positive-table-value
  (implies (unsigned-byte-p 12 addr)
     (and (equal (s14-exp-read-cut-word addr) (nth addr (exp-words)))
          (posp (s14-exp-read-cut-word addr))
          (<= (s14-exp-read-cut-word addr) 1073741824)))
  :hints (("Goal"
   :use ((:instance s14-exp-native-board-word-at (n 4096))
         (:instance s14-exp-legal-model-word (i addr)))
   :in-theory (e/d (unsigned-byte-p integer-range-p s14-exp-board-lookup-matches-training)
                  (s14-exp-read-cut-word exp-words (:e exp-words)
                   s14-all-exp-board-lookup-addresses-match))
   :do-not-induct t)))
