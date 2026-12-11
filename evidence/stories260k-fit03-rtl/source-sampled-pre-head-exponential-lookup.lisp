(in-package "SV")
(include-book "source-sampled-pre-head-exponential-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-encoded-exponential-operand-clamps-to-the-reference-table-index
  (implies (signed-byte-p 64 word)
    (let ((index (max 0 (min 4096 word))))
      (and (natp index) (< index 4097)
           (equal (s03-exp-index-of-signed-word (loghead 64 word)) index))))
  :hints (("Goal"
           :use ((:instance bitops::cancel-loghead-under-logext (m 64) (n 64) (x word)))
           :in-theory (e/d (s03-exp-index-of-signed-word acl2::logext-identity max min)
                           (signed-byte-p bitops::cancel-loghead-under-logext))
           :do-not-induct t))))

(defthmd s03-a-released-exponential-request-delivers-the-exact-sampled-transaction-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (word (cadar (cadr tx)))
       (value (cadddr tx)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (caar decoded) :lut) (equal (cddar decoded) '((:a)))
                  (signed-byte-p 64 word) (equal (s03-head-contact "arg0" pre) (loghead 64 word))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s260-exp-encoded-word-p value)
           (equal (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) post)
                  (list 1 value 0)))))
  :hints (("Goal"
           :use (s03-the-decoded-sampled-exponential-transaction-returns-its-second-argument
                 (:instance s03-the-encoded-exponential-operand-clamps-to-the-reference-table-index
                            (word (cadar (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-an-in-range-trained-exponential-port-word-is-the-exact-reference-read
                            (index (max 0 (min 4096
                                           (cadar (cadr (acl2::s03-sampled-decoded-transaction
                                                         (acl2::stories260k-fixed-rom) sampled))))))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (age 1) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 1) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-an-enabled-released-exponential-clock-returns-the-trained-value-at-the-clamped-operand
                            (pins pin)))
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead nth member-equal
                                        car-cons cdr-cons (:e zp) (:e nfix) (:e equal) (:e <) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
