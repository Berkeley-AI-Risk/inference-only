(in-package "SV")
(include-book "source-pre-head-cache-observer-read-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun-sk s03-cache-observer-read-bits-match-p (count unit half sample word)
  (forall bit
    (implies (and (natp bit) (< bit count))
      (equal (s260-pin-word (s260-pin (append (s260-plane-path unit half bit) "DO") sample) 1 nil)
             (acl2::logbit bit word)))))

(local (defthmd s03-cache-read-bit-agreement-holds-for-the-lower-prefix
  (implies (and (not (zp count)) (s03-cache-observer-read-bits-match-p count unit half sample word))
    (s03-cache-observer-read-bits-match-p (1- count) unit half sample word))
  :hints (("Goal"
           :expand ((s03-cache-observer-read-bits-match-p (1- count) unit half sample word))
           :use ((:instance s03-cache-observer-read-bits-match-p-necc
                            (bit (s03-cache-observer-read-bits-match-p-witness (1- count) unit half sample word))))
           :in-theory (e/d (natp) (s03-cache-observer-read-bits-match-p-necc))
           :do-not-induct t))))

(local (defthmd s03-cache-observer-has-one-read-data-field-per-plane
  (equal (len (s260-port-values (s260-bank-plane-ports count unit half '("DO")) sample))
         (nfix count))
  :hints (("Goal"
           :induct (repeat count 0)
           :in-theory (e/d ((:induction repeat) s03-an-ascending-cache-field-vector-appends-the-new-highest-plane
                            s03-no-cache-planes-means-no-measured-fields acl2::len-of-append)
                           (s260-bank-plane-ports s260-port-values s260-plane-path s260-pin))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-a-binary-high-data-plane-extends-the-assembled-lower-cache-word
  (implies (and (natp (s260-bit-plane-word low)) (bitp (s260-pin-word last 1 nil)))
    (equal (s260-bit-plane-word (append low (list last)))
           (+ (s260-bit-plane-word low) (* (expt 2 (len low)) (s260-pin-word last 1 nil)))))
  :hints (("Goal"
           :induct (len low)
           :in-theory (e/d (len binary-append s260-bit-plane-word natp)
                           (s260-pin-word))
           :do-not '(generalize eliminate-destructors)))))

(local (fgl::def-fgl-thm s03-including-the-final-low-signed-cache-bit-forms-the-next-low-word
  (implies (and (unsigned-byte-p 5 count) (< 0 count) (<= count 16) (signed-byte-p 16 word))
    (equal (+ (loghead (1- count) word) (ash (acl2::logbit (1- count) word) (1- count)))
           (loghead count word)))
  :rule-classes nil))

(local (defthmd s03-the-weight-of-an-observed-cache-bit-is-a-power-of-two
  (implies (and (natp index) (bitp bit))
    (equal (* (expt 2 index) bit) (ash bit index)))
  :hints (("Goal"
           :use ((:instance bitops::ash-is-expt-*-x (bitops::n index) (bitops::x bit)))
           :in-theory (e/d (bitp) (ash))
           :do-not-induct t))))

(local (defthmd s03-an-integer-cache-word-has-a-binary-bit-at-each-index
  (bitp (acl2::logbit index word))
  :hints (("Goal" :in-theory (enable acl2::logbit bitp) :do-not-induct t))))

(local (defthmd s03-a-cropped-cache-word-is-a-natural-number
  (natp (loghead count word))
  :hints (("Goal" :in-theory (enable loghead natp) :do-not-induct t))))

(defthmd s03-the-ordered-cache-data-contacts-decode-the-reference-low-word
  (implies (and (natp count) (<= count 16) (signed-byte-p 16 word)
                (s03-cache-observer-read-bits-match-p count unit half sample word))
    (equal (s260-bit-plane-word (s260-port-values (s260-bank-plane-ports count unit half '("DO")) sample))
           (loghead count word)))
  :hints (("Goal"
           :induct (repeat count word)
           :in-theory (e/d ((:induction repeat) s03-an-ascending-cache-field-vector-appends-the-new-highest-plane
                            s03-no-cache-planes-means-no-measured-fields)
                           (s260-bank-plane-ports s260-port-values s260-plane-path s260-pin s260-pin-word
                            s03-cache-observer-read-bits-match-p-necc))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (s03-cache-read-bit-agreement-holds-for-the-lower-prefix
                 (:instance s03-cache-observer-read-bits-match-p-necc (bit (1- count)))
                 s03-including-the-final-low-signed-cache-bit-forms-the-next-low-word
                 (:instance s03-a-binary-high-data-plane-extends-the-assembled-lower-cache-word
                            (low (s260-port-values (s260-bank-plane-ports (1- count) unit half '("DO")) sample))
                            (last (s260-pin (append (s260-plane-path unit half (1- count)) "DO") sample))))
           :in-theory (e/d (s03-an-ascending-cache-field-vector-appends-the-new-highest-plane
                            s03-cache-observer-has-one-read-data-field-per-plane
                            s03-the-weight-of-an-observed-cache-bit-is-a-power-of-two
                            s03-an-integer-cache-word-has-a-binary-bit-at-each-index
                            s03-a-cropped-cache-word-is-a-natural-number unsigned-byte-p integer-range-p)
                           (s260-bit-plane-word s260-bank-plane-ports s260-port-values s260-pin-word s260-pin
                            s03-cache-observer-read-bits-match-p-necc loghead acl2::logbit)))))
