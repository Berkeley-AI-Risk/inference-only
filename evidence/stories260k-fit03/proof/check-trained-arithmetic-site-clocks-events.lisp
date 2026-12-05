(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-the-local-budget-is-affine-in-its-row-major-rank
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((layout (acl2::m5d-layout pc))
        (plan (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos)))
        (dims (caar plan))
        (rank (+ k (* (or (caddr dims) 1) (+ j (* (or (cadr dims) 1) i)))))
        (width (len (cadar plan)))
        (within (nth 3 layout)))
   (implies (and (consp plan) (natp rank) (natp within) (< within width)
                 (equal (nth 2 layout) width))
      (equal (ts-issue-local-program-budget pc age i j k ell pos)
             (ts-issue-ranked-budget pc age rank ell pos)))))
  (equal (getpropc 'ts-issue-the-pc8-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 8 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 8 row 0 pos))))
  (equal (getpropc 'ts-issue-the-pc48-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 3 row) (unsigned-byte-p 7 col) (<= col pos))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 48 1 row col 0 ell pos))
          (ts-issue-layer-clock-of-site 48 row col pos))))
  (equal (getpropc 'ts-issue-the-pc52-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 52 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 52 row 0 pos))))
  (equal (getpropc 'ts-issue-the-pc65-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 65 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 65 row 0 pos))))
  (equal (getpropc 'ts-issue-the-pc76-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 8 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 76 1 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 76 row 0 pos))))
  (equal (getpropc 'ts-issue-the-pc82-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 8 row))
   (equal (- (ts-issue-layer-start-budget pos) (ts-issue-local-program-budget 82 2 row 0 0 ell pos))
          (ts-issue-layer-clock-of-site 82 row 0 pos))))
  (equal (getpropc 'ts-issue-the-pc96-source-site-has-its-exact-program-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row))
   (equal (- 284832 (ts-issue-local-program-budget 96 2 row 0 0 ell pos))
          (+ 674 (* 152 row)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-arithmetic-site-clocks-events-match)
