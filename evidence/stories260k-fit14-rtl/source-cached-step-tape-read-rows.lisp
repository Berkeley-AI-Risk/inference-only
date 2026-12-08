(in-package "SV")

(include-book "source-cached-step-local-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-tape-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The cached copy slot reads the current token from matching tape storage.

(defthmd s260-the-cached-fetch-tape-has-only-nine-bit-tokens
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx)))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                 s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment))
                 (:instance stories260k-rtl-the-reference-tape-contains-nine-bit-tokens-after-any-binary-history
                   (history (append history segment))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-known-copy-operand-is-integer-and-matches-the-reference-transaction
  (b* ((q (s260-saved-cursor prior fixed))
       (pos (nth 8 q))
       (word (nth pos (acl2::tp-get :tape s))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (equal (nth 2 q) 0)
                  (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s)))
             (and (integerp word)
                  (equal (acl2::m5d-inflight rom s)
                         (list :copy (list (list (list :tape pos) word)) '(:token) word)))))
  :hints (("Goal" :use (s260-a-matched-token-copy-uses-the-current-reference-tape-position)
           :in-theory (union-theories '(unsigned-byte-p integer-range-p) (theory 'minimal-theory)))))


(defthmd s260-the-cached-fetch-position-is-on-the-tape
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx))))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (s260-last-position-agrees-with-tape prior fixed s)
                  (unsigned-byte-p 11 (nth 8 q)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor
                         (s260-state-after-pins segment launched (s260-source-configuration))
                         (s260-source-configuration)))
                   (n (len (acl2::tp-get :tape
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-fetch-tape-word-agrees
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx))))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (s260-last-position-agrees-with-tape prior fixed s)
                  (s260-known-tape-word-p (nth 8 q) prior s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-cached-fetch-position-is-on-the-tape
                 (:instance s260-the-tape-word-is-known-before-a-cached-finishing-edge
                   (probe (nth 8 (s260-saved-cursor
                                   (s260-state-after-pins segment launched (s260-source-configuration))
                                   (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-cached-copy-transaction-has-a-known-integer-operand
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx))))
       (q (s260-saved-cursor prior fixed))
       (pos (nth 8 q))
       (word (nth pos (acl2::tp-get :tape s))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (nth 2 q) 0))
             (and (integerp word)
                  (equal (acl2::m5d-inflight rom s)
                         (list :copy (list (list (list :tape pos) word)) '(:token) word)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-fetch-tape-has-only-nine-bit-tokens
                 s260-the-cached-fetch-position-is-on-the-tape
                 (:instance s260-a-known-copy-operand-is-integer-and-matches-the-reference-transaction
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-cached-tape-fetch-row-equals-its-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (q (s260-saved-cursor before fixed))
       (pos (nth 8 q))
       (word (nth pos (acl2::tp-get :tape s)))
       (fetchp (and (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (and (equal (s260-tape-row nil pre post)
                         (if fetchp (list (list :tape (list :tape pos) word)) nil))
                  (implies fetchp
                    (equal (acl2::m5d-inflight rom s)
                           (list :copy (list (list (list :tape pos) word)) '(:token) word))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-fetch-tape-word-agrees
                 s260-the-cached-copy-transaction-has-a-known-integer-operand
                 (:instance s260-an-aligned-tape-row-observes-the-reference-tape
                   (rx finish-rx)
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-cached-tape-read-row-matches-the-reference
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pins (list 1 finish-rx))
       ((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list pins)) origin rom running))
             (equal (s260-tape-row nil pre post)
                    (s260-reference-tape-read-rows (acl2::m5d-inflight rom s)
                                                  (acl2::tp-get :age s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-aligned-transaction-tape-read-occurs-at-copy
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 s260-cached-tape-fetch-row-equals-its-reference-word
                 (:instance s260-reference-tape-row-for-copy
                   (age (acl2::tp-get :age
                          (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (pos (nth 8 (s260-saved-cursor
                                  (s260-state-after-pins segment launched (s260-source-configuration))
                                  (s260-source-configuration))))
                   (word (nth (nth 8 (s260-saved-cursor
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (s260-source-configuration)))
                              (acl2::tp-get :tape
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-reference-tape-read-rows (:e equal) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
