(in-package "SV")
(include-book "source-settings-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (defthmd s03-appending-a-defined-receiver-byte-preserves-the-byte-list
  (implies (and (s03-settings-byte-list-p bytes) (unsigned-byte-p 8 byte))
    (s03-settings-byte-list-p (append bytes (list byte))))
  :hints (("Goal"
           :induct (len bytes)
           :in-theory (e/d (s03-settings-byte-list-p len binary-append)
                           (unsigned-byte-p integer-range-p))))))

(local (defthmd s03-the-opcode-is-unchanged-when-appending-after-the-first-two-bytes
  (implies (<= 2 (len bytes))
    (equal (cadr (append bytes (list byte))) (cadr bytes)))
  :hints (("Goal"
           :cases ((consp bytes) (consp (cdr bytes)))
           :in-theory (enable len binary-append)
           :do-not-induct t))))

(local (defthmd s03-the-opcode-of-a-typed-prefix-longer-than-one-byte-is-defined
  (implies (and (s03-settings-byte-list-p bytes) (<= 2 (len bytes)))
    (unsigned-byte-p 8 (cadr bytes)))
  :hints (("Goal"
           :cases ((consp bytes) (consp (cdr bytes)))
           :in-theory (e/d (s03-settings-byte-list-p len)
                           (unsigned-byte-p integer-range-p))
           :do-not-induct t))))

(defthmd s03-reference-parsing-preserves-a-defined-bounded-prefix-and-decodes-a-byte-opcode
  (b* (((mv packet next &) (acl2::ts-parse byte partial wait)))
    (implies (and (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial)
                  (or (null byte) (unsigned-byte-p 8 byte)))
      (and (s03-parser-prefix-p next)
           (s03-settings-byte-list-p next)
           (implies (consp packet) (unsigned-byte-p 8 (cadr packet))))))
  :hints (("Goal"
           :use ((:instance s03-appending-a-defined-receiver-byte-preserves-the-byte-list (bytes partial))
                 (:instance s03-the-opcode-is-unchanged-when-appending-after-the-first-two-bytes (bytes partial))
                 (:instance s03-the-opcode-of-a-typed-prefix-longer-than-one-byte-is-defined (bytes partial)))
           :cases ((consp partial) (consp (cdr partial)))
           :in-theory (e/d (acl2::ts-parse s03-parser-prefix-p acl2::len-of-append
                            (:e s03-settings-byte-list-p))
                           (s03-settings-byte-list-p unsigned-byte-p integer-range-p))
           :do-not-induct t)))
