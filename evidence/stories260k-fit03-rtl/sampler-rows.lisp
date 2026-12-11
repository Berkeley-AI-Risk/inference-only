(in-package "SV")
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-sampler-row-lsb (row)
  (* 40 (- 511 (nfix row))))

(defconst *s03-row-read-equations* (s03-sampler-rising-equations '("row_data" "phase")))
(defconst *s03-row-write-equations* (s03-sampler-rising-equations '("rows")))

(fgl::def-fgl-thm stories260k-fit03-source-sampler-reads-the-selected-physical-row
  (implies (and (unsigned-byte-p 4 phase) (or (equal phase 1) (equal phase 8))
                (unsigned-byte-p 9 row)
                (unsigned-byte-p 20480 upper) (unsigned-byte-p 20480 lower))
    (let* ((rows (4vec upper lower))
           (env (s03-live-sampler-env phase (list (cons "rows" rows) (cons "row" row)))))
      (equal (svexlist-eval *s03-row-read-equations* env)
             (list (4vec (loghead 40 (logtail (s03-sampler-row-lsb row) upper))
                         (loghead 40 (logtail (s03-sampler-row-lsb row) lower)))
                   (if (equal phase 1) 2 9)))))
  :rule-classes nil)

(defun s03-sampler-row-store-expression (row word)
  (svex-call
   'concat
   (list 20480
         (svex-call 'partinst
                    (list (svex-call '* (list 40 (svex-call 'b- (list 511
                                  (svex-call 'concat (list 9 row 0))))))
                          40 (make-svar :name "rows" :delay 1) word))
         0)))

(defconst *s03-compiled-score-store*
  (let ((inputs (acons "score_write" 1
                       (remove-assoc-equal "score_write" (s03-live-sampler-env 0 nil)))))
    (with-fast-alist inputs
      (svexlist-rewrite-top (svexlist-compose *s03-row-write-equations* inputs)))))

(defconst *s03-compiled-mass-store*
  (let ((inputs (s03-live-sampler-env 4 nil)))
    (with-fast-alist inputs
      (svexlist-rewrite-top (svexlist-compose *s03-row-write-equations* inputs)))))

(defthm stories260k-fit03-source-sampler-stores-replace-the-selected-forty-bit-row
  (and (equal *s03-compiled-score-store*
              (list (s03-sampler-row-store-expression "score_index" "score")))
       (equal *s03-compiled-mass-store*
              (list (s03-sampler-row-store-expression
                     (make-svar :name "row" :delay 1)
                     (svex-call 'concat (list 31 (make-svar :name "mass" :delay 1) 0))))))
  :rule-classes nil)
