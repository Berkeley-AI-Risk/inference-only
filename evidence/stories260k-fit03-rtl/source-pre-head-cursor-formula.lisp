(in-package "SV")
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-decode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-clock-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(assert-event
  (equal *s03-core-launch-keys*
    (s03-delay-keys '("age" "bad_issue" "bad_result" "block_first" "block_last" "busy" "cancel" "ell"
                      "final_age" "first_pos" "ii" "jj" "kk" "last_pos" "last_q" "live" "ni" "nj" "nk"
                      "pc" "pos" "rst_n" "start"))))

(defund s03-clean-pre-head-controller-inputs (cursor decode first last-pos start)
  (b* (((list & & pc age i j k ell pos limit) cursor)
       ((list op block-first block-last ni nj nk &) decode)
       (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0)))
    (list age 0 0 block-first block-last 1 0 ell retire first i j k last-pos limit 1 ni nj nk pc pos 1 start)))

(defconst *s03-clean-pre-head-overrides*
  (pairlis$ (s03-delay-keys '("bad_issue" "bad_result" "busy" "cancel" "live" "rst_n"))
            '(0 0 1 0 1 1)))

(defconst *s03-clean-pre-head-cursor-equations*
  (with-fast-alist *s03-clean-pre-head-overrides*
    (svexlist-rewrite-top
      (svexlist-compose *s03-launch-cursor-equations* *s03-clean-pre-head-overrides*))))

(assert-event
  (not (intersectp-equal (s03-delay-keys '("first_pos" "last_pos" "start"))
                         (svexlist-vars *s03-clean-pre-head-cursor-equations*))))

(fgl::def-fgl-thm s03-source-pre-head-transition-denotes-the-reference-controller-formula
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (dec (list op block-first lastp ni nj nk 0)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98)
                  (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
                  (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (unsigned-byte-p 4 op) (unsigned-byte-p 8 block-first) (bitp lastp)
                  (unsigned-byte-p 10 ni) (< i ni)
                  (unsigned-byte-p 10 nj) (< j nj)
                  (unsigned-byte-p 10 nk) (< k nk)
                  (< ell 5) (<= pos limit)
                  (implies (<= 90 pc) (equal pos limit)))
      (let* ((env (pairlis$ *s03-core-launch-keys*
                             (s03-clean-pre-head-controller-inputs cursor dec first last-pos start)))
             (physical (svexlist-eval *s03-clean-pre-head-cursor-equations* env))
             (reference (s14-control-expected cursor 1 0 0 0 0 op block-first lastp ni nj nk
                                                1 1 0 1 1 0 1 0 0)))
        (equal physical (s03-cursor-in-launch-field-order (cadr reference))))))
  :rule-classes nil)

(defthmd s03-the-ready-reference-formula-advances-without-fault-or-done-in-the-pre-head-region
  (b* (((list controls model)
        (s14-control-expected (list 1 0 pc age i j k ell pos limit)
          1 0 0 0 0 op block-first lastp ni nj nk 1 1 0 1 1 0 1 0 0)))
    (implies (and (natp pc) (< pc 98))
      (and (equal (nth 1 model) 0)
           (equal (nth 9 model) limit)
           (true-listp model) (equal (len model) 10)
           (equal (nth 4 controls) 0) (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))))
  :hints (("Goal" :in-theory (enable s14-control-expected s14-b nth))))
