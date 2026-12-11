(in-package "SV")
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-observed-core-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-tied-mac-read-rows-emit-the-reference-ordered-events
  (equal (s260-effect-rows :read owner (s03-head-mac-read-rows row col dot coeff activation))
         (list (list :read owner (list :logit row) dot)
               (list :read owner (list :rom :emb 0 row col) coeff)
               (list :read owner (list :n col) activation)))
  :hints (("Goal"
           :in-theory (enable s260-effect-rows s03-head-mac-read-rows)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (index '(acl2::tp-get :index reference))
       (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64))
       (col `(mod ,index 64))
       (dest `(list :logit ,row))
       (key `(list :rom :emb 0 ,row ,col))
       (n-key `(list :n ,col))
       (ram '(acl2::tp-get :ram reference))
       (tape '(acl2::tp-get :tape reference))
       (owner '(acl2::tp-get :owner reference))
       (dot `(acl2::tp-read ,dest ,ram ,rom ,tape))
       (weight `(acl2::tp-read ,key nil ,rom nil))
       (activation `(acl2::tp-read ,n-key ,ram ,rom ,tape))
       (calc `(+ ,dot (* ,weight ,activation)))
       (regs '(s03-physical-head-mac-registers prior))
       (args `(list (list ,dest ,dot) (list ,key ,weight) (list ,n-key ,activation)))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (local (defthmd s03-a-related-mac-observer-has-the-released-age-and-the-disabled-tape-contact
         (implies (and ,@base)
           (and (s03-released-tied-logit-clock-p ,pre ,age ,row ,col)
                (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0)
                (unsigned-byte-p 3 ,age) (unsigned-byte-p 9 ,row) (unsigned-byte-p 6 ,col)))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (sampled reference)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-released-tied-logit-clock-p
                                               s03-released-head-has-only-core-and-score-work-p acl2::tp-pins-p
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-mac-clocks-observe-the-reference-core-events-through-fetch-issue-and-retirement
         (implies (and ,@base (signed-byte-p 40 ,dot) (signed-byte-p 10 ,weight) (signed-byte-p 16 ,activation)
                       (equal (s03-physical-logit-row ,row prior) (loghead 40 ,dot))
                       (equal (s03-physical-final-normalization-word ,col prior) (loghead 16 ,activation))
                       (implies (equal ,age 2)
                         (and (equal (nth 0 ,regs) (loghead 40 ,dot))
                              (equal (nth 1 ,regs) (loghead 10 ,weight))
                              (equal (nth 2 ,regs) (loghead 16 ,activation))
                              (equal (cadr ghost) (s03-head-mac-read-rows ,row ,col ,dot ,weight ,activation))))
                       (implies (equal ,age 7) (equal (s260-pin-word (s03-head-contact "result" ,pre) 40 t) ,calc)))
           (equal (mv-nth 1 (s03-observed-core-edge prior pin ,owner (cadr ghost)))
                  (cond ((equal ,age 0)
                         (list (list :read ,owner ,dest ,dot)
                               (list :read ,owner ,key ,weight) (list :read ,owner ,n-key ,activation)))
                        ((equal ,age 2) (list (list :issue ,owner :mac ,args ,dest)))
                        ((equal ,age 7) (list (list :write ,owner ,dest ,calc)))
                        (t nil))))
         :hints (("Goal"
                  :use (s03-a-related-mac-observer-has-the-released-age-and-the-disabled-tape-contact
                        (:instance stories260k-fit03-the-configured-tied-mac-clock-observes-the-three-fetches-trained-issue-or-logit-retirement-in-order
                                   (pins pin) (age ,age) (row ,row) (col ,col) (owner ,owner)
                                   (earlier-reads (cadr ghost)))
                        (:instance s03-the-tied-mac-read-rows-emit-the-reference-ordered-events
                                   (row ,row) (col ,col) (owner ,owner) (dot ,dot) (coeff ,weight) (activation ,activation))
                        (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                                   (width 40) (word ,dot))
                        (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                                   (width 16) (word ,activation))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 40) (bitops::size1 40) (bitops::i ,dot))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 10) (bitops::size1 10) (bitops::i ,weight))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 16) (bitops::size1 16) (bitops::i ,activation)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p acl2::logext-identity
                                               bitops::cancel-loghead-under-logext bitops::unsigned-byte-p-of-loghead
                                               mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e posp) (:e natp)
                                               (:e nfix) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
