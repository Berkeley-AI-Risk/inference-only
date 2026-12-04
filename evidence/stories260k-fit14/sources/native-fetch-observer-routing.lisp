(in-package "SV")

(include-book "native-fetch-observer-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Keep one entry per argument position. A repeated role consults the same
; physical row, so a conflicting address or value cannot be hidden by sharing.
(defun s14-fetch-history-positions (roles args)
  (if (endp roles)
      nil
    (acons (s14-role-name (car roles)) (car args)
           (s14-fetch-history-positions (cdr roles) (cdr args)))))

(defun s14-fetch-history-read-arguments (positions rows)
  (if (endp positions)
      nil
    (let ((rest (s14-fetch-history-read-arguments (cdr positions) rows)))
      (if (assoc-eq (caar positions) rows)
          (cons (cdar positions) rest)
        rest))))

(defun s14-fetch-history-bank-arguments (bank positions)
  (if (endp positions)
      nil
    (let ((rest (s14-fetch-history-bank-arguments bank (cdr positions))))
      (if (equal bank (caar positions))
          (cons (cdar positions) rest)
        rest))))

(defun s14-fetch-history-row-matches-arguments (row args)
  (if (endp args)
      t
    (and (equal (nth 2 row) (caar args))
         (equal (nth 3 row) (cadar args))
         (s14-fetch-history-row-matches-arguments row (cdr args)))))

(defund s14-fetch-history-bank-provider-p (bank positions rows)
  (let ((row (assoc-eq bank rows)))
    (or (not row)
        (s14-fetch-history-row-matches-arguments row (s14-fetch-history-bank-arguments bank positions)))))

(defun s14-fetch-history-bank-providers-p (banks positions rows)
  (if (endp banks)
      t
    (and (s14-fetch-history-bank-provider-p (car banks) positions rows)
         (s14-fetch-history-bank-providers-p (cdr banks) positions rows))))

(local
 (defthmd s14-fetch-history-bank-arguments-drop-the-first-position
   (implies (s14-fetch-history-bank-provider-p bank (cons position positions) rows)
            (s14-fetch-history-bank-provider-p bank positions rows))
   :hints (("Goal"
            :in-theory (e/d (s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments
                              s14-fetch-history-row-matches-arguments)
                             (assoc-equal nth))
            :do-not-induct t))))

(defthmd s14-fetch-history-bank-providers-drop-the-first-position
  (implies (s14-fetch-history-bank-providers-p banks (cons position positions) rows)
           (s14-fetch-history-bank-providers-p banks positions rows))
  :hints (("Goal" :induct (len banks)
           :in-theory (enable s14-fetch-history-bank-arguments-drop-the-first-position))))

(defthmd s14-fetch-history-provider-lookup
  (implies (and (member-equal bank banks)
                (s14-fetch-history-bank-providers-p banks positions rows))
           (s14-fetch-history-bank-provider-p bank positions rows))
  :hints (("Goal" :induct (len banks))))

(defthmd s14-fetch-history-head-position-matches-its-bank-provider
  (let ((row (assoc-eq bank rows)))
    (implies (and row (s14-fetch-history-bank-provider-p bank (acons bank arg positions) rows))
             (and (equal (nth 2 row) (car arg))
                  (equal (nth 3 row) (cadr arg)))))
  :hints (("Goal"
           :in-theory (e/d (s14-fetch-history-bank-provider-p s14-fetch-history-bank-arguments
                             s14-fetch-history-row-matches-arguments acons)
                            (assoc-equal nth))
           :do-not-induct t)))

(defthmd s14-fetch-history-bank-providers-give-the-exact-routed-phase
  (let ((positions (s14-fetch-history-positions roles args)))
    (implies (and (subsetp-equal (s14-role-names roles) banks)
                  (s14-fetch-history-bank-providers-p banks positions rows))
             (s14-fetch-each-argument-routed-p roles rows
                 (s14-fetch-history-read-arguments positions rows))))
  :hints (("Goal" :induct (s14-fetch-history-positions roles args)
           :in-theory (e/d (s14-fetch-history-bank-providers-drop-the-first-position
                             s14-fetch-history-provider-lookup
                             s14-fetch-history-head-position-matches-its-bank-provider
                             s14-fetch-each-argument-routed-p s14-fetch-history-positions
                             s14-fetch-history-read-arguments s14-role-names subsetp-equal acons)
                            (s14-fetch-history-bank-providers-p s14-fetch-history-bank-provider-p
                             s14-fetch-history-bank-arguments s14-role-name assoc-equal nth)))
          ("Subgoal *1/2"
           :use ((:instance s14-fetch-history-provider-lookup
                    (bank (s14-role-name (car roles)))
                    (positions (s14-fetch-history-positions roles args)))
                 (:instance s14-fetch-history-head-position-matches-its-bank-provider
                    (bank (s14-role-name (car roles))) (arg (car args))
                    (positions (s14-fetch-history-positions (cdr roles) (cdr args))))))))
