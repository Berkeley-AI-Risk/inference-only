(in-package "SV")
(include-book "source-parser-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defconst *s03-physical-parser-prefix-fields* (take 6 *s03-parser-output-state-paths*))
(defconst *s03-physical-parser-prefix-equations* (take 6 *s03-parser-register-equations*))

(defund s03-parser-prefix-clock (inputs)
  (svexlist-eval *s03-physical-parser-prefix-equations*
                (pairlis$ *s03-parser-input-and-state-paths* inputs)))

(local (defthmd s03-taking-the-parser-prefix-commutes-with-evaluating-its-equations
  (implies (<= (nfix n) (len equations))
    (equal (take n (svexlist-eval equations env))
           (svexlist-eval (take n equations) env)))
  :hints (("Goal" :induct (take n equations)
           :in-theory (enable take svexlist-eval)))))

(local (defthmd s03-taking-the-declared-parser-prefix-commutes-with-measuring-the-contacts
  (implies (<= (nfix n) (len paths))
    (equal (take n (s03-measured-paths paths pre)) (s03-measured-paths (take n paths) pre)))
  :hints (("Goal" :induct (take n paths)
           :in-theory (enable take s03-measured-paths)))))

(defthmd s03-the-actual-source-edge-clocks-the-six-parser-fields-using-the-checked-prefix-equations
  (b* (((mv & pre post) (s03-source-edge env)))
    (equal (s03-measured-paths *s03-physical-parser-prefix-fields* post)
           (s03-parser-prefix-clock (s03-measured-paths *s03-parser-input-and-state-paths* pre))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
                 (:instance s03-taking-the-declared-parser-prefix-commutes-with-measuring-the-contacts
                            (n 6) (paths *s03-parser-output-state-paths*) (pre (mv-nth 2 (s03-source-edge env))))
                 (:instance s03-taking-the-parser-prefix-commutes-with-evaluating-its-equations
                            (n 6) (equations *s03-parser-register-equations*)
                            (env (pairlis$ *s03-parser-input-and-state-paths*
                                            (s03-measured-paths *s03-parser-input-and-state-paths*
                                                                (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-parser-prefix-clock s03-update-observed-parser-state (:e len) (:e nfix)
                                        (:e <) (:e take) (:e <))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-unwritten-seed-words-and-the-cache-count-do-not-feed-the-six-parser-fields
  (let ((packet (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner)))
    (equal (s03-parser-prefix-clock (append packet (list pending cached)))
           (s03-parser-prefix-clock (append packet '(0 0)))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-physical-parser-prefix-equations*)
                            (env1 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner pending cached)))
                            (env2 (pairlis$ *s03-parser-input-and-state-paths*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner 0 0)))))
           :in-theory (e/d (s03-parser-prefix-clock svex-envs-agree svex-env-lookup-of-cons-split
                            svexlist-vars pairlis$)
                           (svexlist-eval svex-env-lookup))))))

(defthmd s03-the-six-physical-parser-fields-follow-the-parser-spec-even-when-the-pending-seed-is-unknown
  (let ((packet (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner)))
    (implies (and (bitp rst) (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                  (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                  (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (unsigned-byte-p 8 length) (bitp core-busy) (bitp sampler-busy)
                  (bitp done) (unsigned-byte-p 9 winner))
      (equal (s03-parser-prefix-clock (append packet (list pending cached)))
             (take 6 (s03-parser-register-spec rst valid sending index opcode lo hi crc rx wait length
                                               core-busy sampler-busy done winner 0 0)))))
  :hints (("Goal"
           :use (s03-unwritten-seed-words-and-the-cache-count-do-not-feed-the-six-parser-fields
                 (:instance stories260k-fit03-source-packet-cut-registers (pending-seed 0) (cached 0))
                 (:instance s03-taking-the-parser-prefix-commutes-with-evaluating-its-equations
                            (n 6) (equations *s03-parser-register-equations*)
                            (env (pairlis$ *s03-parser-input-and-state-paths*
                                            (list rst valid sending index opcode lo hi crc rx wait length
                                                  core-busy sampler-busy done winner 0 0)))))
           :in-theory (union-theories '(s03-parser-prefix-clock s03-parser-register-next
                                        (:e append) binary-append (:e len) (:e take) (:e nfix) (:e <)
                                        (:e unsigned-byte-p) (:e equal) (:e <) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
