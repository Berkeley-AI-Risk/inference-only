(in-package "SV")
(include-book "source-fit03-weight-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s03-reference-final-normalization-gains ()
  (caar (acl2::tp-get :final (acl2::stories260k-fixed-rom))))

(local (defund s03-fit03-final-normalization-image-matches-the-reference-p ()
  (equal (take 64 (nthcdr 259968 (s260-trained-rom-words :weights)))
         (s03-reference-final-normalization-gains))))

(local (defthmd s03-the-released-weight-image-ends-in-the-reference-final-normalization-gains
  (s03-fit03-final-normalization-image-matches-the-reference-p)
  :hints (("Goal" :in-theory (union-theories '((:e s03-fit03-final-normalization-image-matches-the-reference-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-final-normalization-operation-addresses-its-gains-by-lane
  (equal (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)
         (ifix (nth lane (s03-reference-final-normalization-gains))))
  :hints (("Goal"
           :in-theory (e/d (acl2::tp-read s03-reference-final-normalization-gains nth)
                           ((:e s03-reference-final-normalization-gains)
                            acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(defthm stories260k-fit03-every-released-final-normalization-gain-word-matches-the-trained-reference-lane
  (implies (unsigned-byte-p 6 lane)
    (equal (loghead 10 (nth (+ 259968 lane) (s260-trained-rom-words :weights)))
           (loghead 10 (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))))
  :hints (("Goal"
           :use (s03-the-released-weight-image-ends-in-the-reference-final-normalization-gains
                 s03-the-reference-final-normalization-operation-addresses-its-gains-by-lane
                 (:instance acl2::nth-of-take
                            (i lane) (n 64) (l (nthcdr 259968 (s260-trained-rom-words :weights))))
                 (:instance acl2::nth-of-nthcdr
                            (acl2::n lane) (acl2::m 259968) (acl2::x (s260-trained-rom-words :weights))))
           :in-theory (e/d (s03-fit03-final-normalization-image-matches-the-reference-p unsigned-byte-p integer-range-p)
                           ((:e s03-fit03-final-normalization-image-matches-the-reference-p)
                            acl2::tp-read acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
                            s03-reference-final-normalization-gains (:e s03-reference-final-normalization-gains)
                            s260-trained-rom-words (:e s260-trained-rom-words) take nthcdr nth loghead
                            acl2::nth-of-take acl2::nth-of-nthcdr))))
  :rule-classes nil)
