(in-package "SV")
(include-book "source-pre-head-issue-destination-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-pre-head-index-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-reference-issue-destination-has-observer-shape-p (dst path)
  (let ((bank (car dst)))
    (if (not path)
        (equal dst (list bank))
      (case bank
        ((:kc :vc)
         (and (equal dst (list bank (nth 1 dst) (nth 2 dst) (nth 3 dst)))
              (unsigned-byte-p 3 (nth 1 dst))
              (unsigned-byte-p 7 (nth 2 dst)) (unsigned-byte-p 5 (nth 3 dst))))
        ((:score :prob)
         (and (equal dst (list bank (nth 1 dst) (nth 2 dst)))
              (unsigned-byte-p 10 (nth 1 dst)) (unsigned-byte-p 7 (nth 2 dst))))
        (otherwise
         (and (not (member-eq bank '(:weights :rotary :exp :rom :tape)))
              (equal dst (list bank (nth 1 dst))) (natp (nth 1 dst))))))))

(local (defun s03-issue-destination-shape-events (count)
  (if (zp count)
      nil
    (let* ((pc (1- count))
           (kind 's03-issue-destination-layout)
           (site (acl2::packn-pos (list 's03-issue-destination-layout-at- pc) kind))
           (through (acl2::packn-pos (list 's03-issue-destination-layout-below- count) kind))
           (before (acl2::packn-pos (list 's03-issue-destination-layout-below- pc) kind)))
      (list*
       `(local (defthm ,through
          (implies (and (natp pc) (< pc ,count)
                        (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
            (s03-reference-issue-destination-has-observer-shape-p
             (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
                               (acl2::s03-numbered-site-index-environment i j k ell pos))
             (s03-pre-head-issue-write-path pc)))
          :hints (("Goal" :cases ((equal pc ,pc))
                   :use (,site ,@(if (zp pc) nil (list before)))
                   :in-theory (union-theories '(natp (:e <) (:e nth) (:e cdr) (:e car) (:e s03-pre-head-issue-write-path)) (theory 'minimal-theory))
                   :do-not-induct t))
          :rule-classes nil))
       `(local (fgl::def-fgl-thm ,site
          (implies (s14-progress-domain (list 1 0 ,pc age i j k ell pos limit))
            (s03-reference-issue-destination-has-observer-shape-p
             (acl2::tp-address ',(cadr (nth pc *s14-pc-insns*))
                               (acl2::s03-numbered-site-index-environment i j k ell pos))
             ',(s03-pre-head-issue-write-path pc)))
          :rule-classes nil))
       (s03-issue-destination-shape-events pc))))))

(make-event (cons 'progn (reverse (s03-issue-destination-shape-events 98))))

(defthmd s03-the-numbered-reference-destination-fits-its-physical-issue-address-layout
  (implies (and (natp pc) (< pc 98)
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (s03-reference-issue-destination-has-observer-shape-p
      (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
                        (acl2::s03-numbered-site-index-environment i j k ell pos))
      (s03-pre-head-issue-write-path pc)))
  :hints (("Goal" :use (s03-issue-destination-layout-below-98)
           :in-theory (theory 'minimal-theory))))

(local (fgl::def-fgl-thm s03-the-packed-cache-write-word-has-exactly-the-declared-fields
  (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 time) (unsigned-byte-p 5 lane))
    (let ((flat (+ (* 4096 ell) (* 32 time) lane)))
      (and (natp flat)
           (equal (logtail 12 flat) ell)
           (equal (loghead 7 (logtail 5 flat)) time)
           (equal (loghead 5 flat) lane))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-packed-attention-write-word-has-exactly-the-declared-fields
  (implies (and (unsigned-byte-p 10 row) (unsigned-byte-p 7 col))
    (let ((flat (+ (* 128 row) col)))
      (and (natp flat)
           (equal (logtail 7 flat) row) (equal (loghead 7 flat) col))))
  :rule-classes nil))

(local (defthmd s03-the-cache-observer-decodes-the-packed-write-address
  (implies (and (member-equal bank '(:kc :vc))
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 time) (unsigned-byte-p 5 lane))
    (equal (s260-address-from-pins bank (s14-flat-address (list bank ell time lane)))
           (list bank ell time lane)))
  :hints (("Goal"
           :use (s03-the-packed-cache-write-word-has-exactly-the-declared-fields
                 (:instance bitops::floor-to-logtail (bitops::n 12) (bitops::i (+ (* 4096 ell) (* 32 time) lane)))
                 (:instance bitops::floor-to-logtail (bitops::n 5) (bitops::i (+ (* 4096 ell) (* 32 time) lane)))
                 (:instance bitops::mod-to-loghead (bitops::n 7) (bitops::i (logtail 5 (+ (* 4096 ell) (* 32 time) lane))))
                 (:instance bitops::mod-to-loghead (bitops::n 5) (bitops::i (+ (* 4096 ell) (* 32 time) lane))))
           :in-theory (union-theories '(s260-address-from-pins s14-flat-address member-equal natp
                                        nth car-cons cdr-cons (:t acl2::logtail-type) (:e ash) (:e equal)
                                        (:e zp) (:e <) (:e nfix) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-attention-observer-decodes-the-packed-write-address
  (implies (and (member-equal bank '(:score :prob))
                (unsigned-byte-p 10 row) (unsigned-byte-p 7 col))
    (equal (s260-address-from-pins bank (s14-flat-address (list bank row col)))
           (list bank row col)))
  :hints (("Goal"
           :use (s03-the-packed-attention-write-word-has-exactly-the-declared-fields
                 (:instance bitops::floor-to-logtail (bitops::n 7) (bitops::i (+ (* 128 row) col)))
                 (:instance bitops::mod-to-loghead (bitops::n 7) (bitops::i (+ (* 128 row) col))))
           :in-theory (union-theories '(s260-address-from-pins s14-flat-address member-equal natp
                                        nth car-cons cdr-cons (:e ash) (:e equal)
                                        (:e zp) (:e <) (:e nfix) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-direct-write-address-keeps-the-numbered-array-coordinate
  (implies (and (natp index)
                (not (member-equal bank '(:kc :vc :score :prob :weights :rotary :exp :rom :tape))))
    (equal (s260-address-from-pins bank (s14-flat-address (list bank index)))
           (list bank index)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-address-from-pins s14-flat-address member-equal natp nfix
                                        nth car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-reference-destination-in-the-observer-layout-round-trips-through-the-issue-address
  (implies (and path (s03-reference-issue-destination-has-observer-shape-p dst path))
    (equal (s260-address-from-pins (car dst) (s14-flat-address dst)) dst))
  :hints (("Goal"
           :use ((:instance s03-the-cache-observer-decodes-the-packed-write-address
                            (bank (car dst)) (ell (nth 1 dst)) (time (nth 2 dst)) (lane (nth 3 dst)))
                 (:instance s03-the-attention-observer-decodes-the-packed-write-address
                            (bank (car dst)) (row (nth 1 dst)) (col (nth 2 dst)))
                 (:instance s03-a-direct-write-address-keeps-the-numbered-array-coordinate
                            (bank (car dst)) (index (nth 1 dst))))
           :in-theory (union-theories '(s03-reference-issue-destination-has-observer-shape-p
                                        member-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
