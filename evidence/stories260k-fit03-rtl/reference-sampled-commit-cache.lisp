(in-package "ACL2")
(include-book "reference-sampled-sampler-command-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-reset-numerical"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-prior-length-selects-the-entire-original-tape-after-a-token-is-stored
  (implies (true-listp tape)
    (equal (take (len tape) (append tape (list token))) tape))
  :hints (("Goal"
           :induct (len tape)
           :in-theory (enable len take binary-append)))))

(local (defthmd s03-saving-a-token-with-a-computed-prior-tape-ram-establishes-the-idle-numerical-state
  (implies (and (true-listp tape)
                (equal (tp-get :tape next) (append tape (list token)))
                (equal (tp-get :cached next) (len tape))
                (m5d-agree *m5d-head-writes* (tp-get :ram next) (m5d-full-ram rom tape)))
    (m5d-idle-numerical-p next rom))
  :hints (("Goal"
           :use (s03-the-prior-length-selects-the-entire-original-tape-after-a-token-is-stored)
           :in-theory (union-theories '(m5d-idle-numerical-p true-listp-of-append len-of-append
                                        nfix (:type-prescription len) (:e len) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-terminal-reference-clock-keeps-a-ready-cache-for-the-entire-prior-tape
  (let* ((tape (tp-get :tape s))
         (prefix (tp-get :prefix s)) (mass (tp-get :row-data s)) (target (tp-get :target s))
         (next (mv-nth 0 (ts-cycle pins edge rom s))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                  (not (s03-sampled-reference-receives-clear-p s))
                  (equal (tp-get :phase s) :cross) (equal (tp-get :row s) 511)
                  (natp prefix) (integerp mass) (natp target) (natp (tp-get :selected s))
                  (true-listp tape) (m5d-agree *m5d-head-writes* (tp-get :ram s) (m5d-full-ram rom tape)))
      (and (m5d-idle-numerical-p next rom)
           (equal (tp-get :cached next) (len tape))
           (equal (tp-get :ram next) (tp-get :ram s)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                            (sampled s))
                 (:instance s03-a-released-sampler-pin-retains-the-reference-ram-and-request-fields-through-commit
                            (field :ram))
                 (:instance s03-saving-a-token-with-a-computed-prior-tape-ram-establishes-the-idle-numerical-state
                            (next (mv-nth 0 (ts-cycle pins edge rom s))) (tape (tp-get :tape s))
                            (token (if (ts-cdf-cross-p (tp-get :prefix s) (tp-get :row-data s) (tp-get :target s))
                                       511 (tp-get :selected s)))))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
