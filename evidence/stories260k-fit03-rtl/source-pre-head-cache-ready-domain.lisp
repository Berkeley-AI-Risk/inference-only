(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Bank 0 is the key cache and bank 1 is the value cache. The cache
; copy block alternates key and value writes for each coordinate.
(defund s03-cursor-requires-initialized-cache-key-p (bank layer time coord cursor)
  (b* (((list & & pc & lane & & ell pos &) cursor))
    (or (< time pos)
        (and (equal time pos)
             (or (<= 90 pc)
                 (< layer ell)
                 (and (equal layer ell)
                      (or (< 39 pc)
                          (and (member-equal pc '(38 39))
                               (or (< coord lane)
                                   (and (equal pc 39) (equal bank 0) (equal coord lane)))))))))))

(defund s03-ready-core-clock-stores-the-cache-key-p (bank layer time coord cursor)
  (b* (((list & & pc age lane & & ell pos &) cursor))
    (and (equal age 7)
         (equal pc (if (equal bank 0) 38 39))
         (equal layer ell) (equal time pos) (equal coord lane))))

(local (in-theory (enable s03-cursor-requires-initialized-cache-key-p
                          s03-ready-core-clock-stores-the-cache-key-p)))

(local (defun s03-cache-ready-bound-rule-name (count)
  (acl2::packn-pos (list 's03-checked-cache-ready-domain-below- count) 's03-cache-ready-bound-rule-name)))

(local (defun s03-cache-ready-step-for-site (pc)
  `(let ((before (list 1 0 ,pc age i j k ell pos limit)))
     (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
                   (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                   (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                   (bitp bank)
                   (unsigned-byte-p 3 layer) (< layer 5)
                   (unsigned-byte-p 7 time) (unsigned-byte-p 5 coord)
                   (s14-progress-domain before))
       (let ((after (cadr (s14-progress-row before 91))))
         (iff (s03-cursor-requires-initialized-cache-key-p bank layer time coord after)
              (or (s03-cursor-requires-initialized-cache-key-p bank layer time coord before)
                  (s03-ready-core-clock-stores-the-cache-key-p bank layer time coord before))))))))

(local (defun s03-cache-ready-domain-events (count)
  (if (zp count) nil
    (let* ((pc (1- count))
           (site (acl2::packn-pos (list 's03-checked-cache-ready-domain-at- pc) 's03-cache-ready-domain-events)))
      (list*
       `(local (defthmd ,(s03-cache-ready-bound-rule-name count)
          (implies (and (natp pc) (< pc ,count)) ,(s03-cache-ready-step-for-site 'pc))
          :hints (("Goal"
                   :cases ((equal pc ,pc))
                   :use (,site ,@(if (zp pc) nil (list (s03-cache-ready-bound-rule-name pc))))
                   :in-theory (union-theories '(natp (:e <)) (theory 'minimal-theory))
                   :do-not-induct t))))
       `(local (fgl::def-fgl-thm ,site ,(s03-cache-ready-step-for-site pc) :rule-classes nil))
       (s03-cache-ready-domain-events pc))))))

(make-event (cons 'progn (reverse (s03-cache-ready-domain-events 98))))

(make-event
 (value `(defthm stories260k-fit03-the-running-cache-domain-extends-only-by-the-retiring-logical-cache-key
           (implies (and (natp pc) (< pc 98)) ,(s03-cache-ready-step-for-site 'pc))
           :hints (("Goal"
                    :use (,(s03-cache-ready-bound-rule-name 98))
                    :in-theory (theory 'minimal-theory)))
           :rule-classes nil)))

(fgl::def-fgl-thm stories260k-fit03-every-pre-head-cache-read-requires-an-initialized-logical-key
  (let ((cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(43 51)) (unsigned-byte-p 7 age)
                  (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (s14-progress-domain cursor))
      (let ((bank (if (equal pc 43) 0 1))
            (coord (+ (* 8 (logtail 1 i)) k)))
        (and (unsigned-byte-p 7 j) (unsigned-byte-p 5 coord) (<= j pos)
             (s03-cursor-requires-initialized-cache-key-p bank ell j coord cursor)))))
  :rule-classes nil)

(fgl::def-fgl-thm s03-a-pre-head-cache-copy-cursor-has-a-five-bit-lane-and-retires-at-age-seven
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(38 39)) (unsigned-byte-p 7 age)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (and (unsigned-byte-p 5 i)
         (equal (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7) 7)))
  :rule-classes nil)

(defthmd s03-a-cached-request-starts-with-just-its-previously-cached-cache-keys
  (implies (and (natp cached) (natp layer))
    (equal (s03-cursor-requires-initialized-cache-key-p bank layer time coord
                                                        (list 1 0 0 0 0 0 0 0 cached limit))
           (< time cached)))
  :hints (("Goal" :in-theory (enable s03-cursor-requires-initialized-cache-key-p))))
