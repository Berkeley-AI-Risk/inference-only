(in-package "SV")
(include-book "source-settings-reference-byte"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(defund s03-settings-bytes-of-partial-packet (partial)
  (if (equal (cadr partial) 3) (cdddr partial) nil))

(local (defthm s03-appending-a-byte-beyond-the-settings-header-keeps-the-opcode
  (implies (<= 2 (len partial))
    (equal (cadr (append partial (list byte))) (cadr partial)))
  :hints (("Goal"
           :cases ((consp partial) (consp (cdr partial)))
           :in-theory (enable len binary-append)))))

(local (defthm s03-appending-a-byte-beyond-the-settings-header-extends-its-payload
  (implies (<= 3 (len partial))
    (equal (cdddr (append partial (list byte)))
           (append (cdddr partial) (list byte))))
  :hints (("Goal"
           :cases ((consp partial) (consp (cdr partial)) (consp (cddr partial)))
           :in-theory (enable len binary-append)))))

(local (defthmd s03-a-list-has-a-fourth-position-exactly-when-its-length-exceeds-three
  (iff (consp (cdddr words)) (< 3 (len words)))
  :hints (("Goal"
           :cases ((consp words) (consp (cdr words)) (consp (cddr words)))
           :in-theory (enable len)
           :do-not-induct t))))

(local (defthmd s03-an-appended-byte-with-a-shorter-old-header-cannot-create-a-settings-payload
  (implies (< (len partial) 3)
    (not (consp (cdddr (append partial (list byte))))))
  :hints (("Goal"
           :use ((:instance s03-a-list-has-a-fourth-position-exactly-when-its-length-exceeds-three
                            (words (append partial (list byte)))))
           :in-theory (e/d (acl2::len-of-append) (binary-append len))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-saved-packet-payload-is-a-cons
  (implies (and (true-listp partial) (cdddr partial))
    (consp (cdddr partial)))
  :hints (("Goal" :in-theory (enable true-listp)))))

(defthmd s03-reference-parsing-drops-the-settings-payload-or-appends-exactly-the-captured-byte
  (b* (((mv & next &) (acl2::ts-parse byte partial wait))
       (old (s03-settings-bytes-of-partial-packet partial))
       (captured (s03-reference-settings-payload-bytes-at-edge partial byte))
       (new (s03-settings-bytes-of-partial-packet next)))
    (implies (s03-parser-prefix-p partial)
      (or (not new) (equal new (append old captured)))))
  :hints (("Goal"
           :use (s03-an-appended-byte-with-a-shorter-old-header-cannot-create-a-settings-payload
                 (:instance s03-a-nonempty-saved-packet-payload-is-a-cons
                            (partial (append partial (list byte)))))
           :in-theory (enable acl2::ts-parse s03-parser-prefix-p
                              s03-settings-bytes-of-partial-packet s03-reference-settings-payload-bytes-at-edge)
           :do-not-induct t)))
