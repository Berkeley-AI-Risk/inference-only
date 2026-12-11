(in-package "SV")
(include-book "source-parser-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defund s03-reference-packet-command-effects (packet length core-busy sampler-busy done winner)
  (let* ((frame (if (eq packet :timeout) nil packet))
         (settings (equal (cadr frame) 3))
         (op (if settings :settings (acl2::tp-kind frame)))
         (argument (acl2::tp-token frame))
         (idle (and (equal core-busy 0) (equal sampler-busy 0)))
         (clear (and (equal op 2) (equal argument 0)))
         (appendp (and idle (equal op 0) (< argument 512) (< length 128)))
         (start (and idle (equal op 1) (equal argument 0) (< 0 length) (<= length 128)))
         (seed (and idle settings (equal (nth 2 frame) 2) (equal length 0)
                    (equal (acl2::tp-crc (take 19 frame) 0) (nth 19 frame))))
         (respond (or clear (equal done 1) (and idle packet (not start)))))
    (list (if (eq packet :timeout) 1 0) (if clear 1 0) (if appendp 1 0) (if start 1 0) (if seed 1 0)
          (if respond 1 0)
          (if respond (cond ((equal done 1) winner) (seed 2) (t 0)) nil)
          (if respond
              (cond (clear #x82) ((equal done 1) #x81)
                    ((or (eq packet :timeout) (eq op :malformed)) #xcf)
                    (seed #x83)
                    (settings (if (and (equal (acl2::tp-crc (take 19 frame) 0) (nth 19 frame))
                                       (<= (nth 2 frame) 3)) #xc3 #xcf))
                    (appendp #x80) (t (logior #xc0 (nfix op))))
            nil))))

(defund s03-packet-observable-effects (outputs)
  (if (equal (nth 5 outputs) 1) outputs
    (append (take 6 outputs) '(nil nil))))

(local (defthmd s03-parsed-packet-at-a-completed-prefix-retains-the-old-header-and-crc
  (implies (and (true-listp partial) (consp partial) (equal (len partial) n) (natp n))
    (and (equal (take n (append partial (list byte))) partial)
         (equal (nth n (append partial (list byte))) byte)
         (implies (<= 4 n)
           (and (equal (nth 1 (append partial (list byte))) (nth 1 partial))
                (equal (nth 2 (append partial (list byte))) (nth 2 partial))
                (equal (nth 3 (append partial (list byte))) (nth 3 partial))))))
  :hints (("Goal" :in-theory (enable acl2::take-of-append acl2::nth-of-append)))))

(local (defthmd s03-typed-packet-header-converts-the-normal-argument-without-cropping
  (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (< hi 16))
    (equal (+ lo (ash (loghead 4 hi) 8)) (+ lo (* 256 hi))))
  :hints (("Goal" :in-theory (enable acl2::loghead-identity ash floor unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-on-a-released-parser-clock-the-command-cut-and-reference-frame-select-the-same-observable-effects
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait))
       (out (s03-packet-controls 1 (if (null byte) 0 1) 0 index opcode lo hi crc byte wait length
                                 core-busy sampler-busy done winner)))
    (implies (and (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
                  (or (null byte) (unsigned-byte-p 8 byte)) (natp wait)
                  (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                  (unsigned-byte-p 8 length) (bitp core-busy) (bitp sampler-busy) (bitp done))
      (equal (s03-packet-observable-effects out)
             (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner))))
  :hints (("Goal"
           :use ((:instance s03-parsed-packet-at-a-completed-prefix-retains-the-old-header-and-crc (n (len partial)))
                 s03-typed-packet-header-converts-the-normal-argument-without-cropping)
           :in-theory (e/d (s03-parser-prefix-matches-registers-p s03-parser-prefix-p acl2::ts-parse
                            s03-packet-observable-effects s03-reference-packet-command-effects s03-packet-controls
                            acl2::tp-kind acl2::tp-token unsigned-byte-p integer-range-p acl2::take-of-append
                            acl2::nth-of-append bitp)
                           (acl2::tp-crc loghead ash logior take nth append))))
  :rule-classes nil)
