(in-package "SV")

(include-book "service-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-ram-bind" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; A half-open interval in execution order.
(defun fq684-slots (lo hi)
  (if (or (zp hi) (<= hi (nfix lo))) nil
    (append (fq684-slots lo (1- hi)) (list (1- hi)))))

; A monitor of native events since the most recent STEP. It never
; consults the next phase, a replay length, or a publication calendar.
; The reads are the values of the synchronous RAM output at the NEXT
; low sample. Preserve the complete sequence, including repeated values.
; Fields are opening clock ordinal, base, entry list, addresses, values,
; and the list of words written by generated_commit.
(defund fq684-observe (n tape action address data prior)
  (case action
    (:step (list n address tape nil nil nil))
    (:read (list (nth 0 prior) (nth 1 prior) (nth 2 prior)
                 (append (nth 3 prior) (list address))
                 (append (nth 4 prior) (list data)) (nth 5 prior)))
    (:publish (list (nth 0 prior) (nth 1 prior) (nth 2 prior)
                    (nth 3 prior) (nth 4 prior) (append (nth 5 prior) (list data))))
    (otherwise prior)))

; Each read consumes the next element of the suffix. No restriction on
; the number of non-reading clocks between two reads.
(defund fq684-accounts (rec tape frontier held)
  (let ((lo (nth 1 rec)) (source (nth 2 rec)) (writes (nth 5 rec)))
    (and (true-listp source) (natp lo) (< lo (len source))
         (natp frontier) (<= lo frontier) (<= frontier (len source))
         (equal (nth 3 rec) (fq684-slots lo frontier))
         (true-listp (nth 4 rec))
         (equal (append (nth 4 rec) (nthcdr frontier source))
                (nthcdr lo source))
         (if held
             (and (equal frontier (len source))
                  (equal writes (list (car writes)))
                  (equal tape (append source writes)))
           (and (equal tape source) (equal writes nil))))))

; A surviving transition can start a job, advance its read prefix,
; publish once, or leave the observation unchanged.
(defund fq684-account-edge (live held frontier tape action address data
                                 next-held next-frontier next-tape)
  (if (eq action :step)
      (and (not live) (true-listp tape) (natp address) (< address (len tape))
           (not next-held) (equal next-frontier address) (equal next-tape tape))
    (and live
         (case action
           (:read (and (not held) (not next-held)
                       (equal address frontier) (< frontier (len tape))
                       (equal data (nth frontier tape)) (equal next-tape tape)
                       (equal next-frontier (+ 1 frontier))))
           (:publish (and (not held) next-held
                          (equal frontier (len tape)) (equal next-frontier frontier)
                          (equal next-tape (append tape (list data)))))
           (otherwise (and (equal held next-held) (equal next-frontier frontier)
                           (equal next-tape tape)))))))

(local
 (defthm fq684-pop-suffix
   (implies (and (natp i) (< i (len xs)))
            (equal (cons (nth i xs) (nthcdr (+ 1 i) xs)) (nthcdr i xs)))
   :hints (("Goal" :induct (nthcdr i xs)
            :in-theory (enable nthcdr nth)))))

(local
 (defthm fq684-slots-advance
   (implies (and (natp lo) (natp hi) (<= lo hi))
            (equal (fq684-slots lo (+ 1 hi))
                   (append (fq684-slots lo hi) (list hi))))
   :hints (("Goal" :expand (fq684-slots lo (+ 1 hi))))))

(defthm fq684-transcript-induction-step
  (implies (and (fq684-account-edge live held frontier tape action address data
                                    next-held next-frontier next-tape)
                (implies live (fq684-accounts rec tape frontier held)))
           (fq684-accounts (fq684-observe n tape action address data rec)
                           next-tape next-frontier next-held))
  :hints (("Goal"
           :cases ((eq action :step) (eq action :read) (eq action :publish))
           :in-theory (e/d (fq684-account-edge fq684-observe fq684-accounts nth
                             acl2::associativity-of-append)
                            ((tau-system) nthcdr))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-nthcdr-end
   (implies (true-listp xs) (equal (nthcdr (len xs) xs) nil))
   :hints (("Goal" :induct (len xs) :in-theory (enable nthcdr)))))

(defthm fq684-transcript-at-publication
  (implies (fq684-accounts rec tape frontier t)
           (let ((lo (nth 1 rec)) (source (nth 2 rec)) (writes (nth 5 rec)))
             (and (natp lo) (< lo (len source))
                  (equal frontier (len source))
                  (equal (nth 3 rec) (fq684-slots lo (len source)))
                  (equal (nth 4 rec) (nthcdr lo source))
                  (equal writes (list (car writes)))
                  (equal tape (append source writes)))))
  :hints (("Goal" :in-theory (enable fq684-accounts) :do-not-induct t))
  :rule-classes nil)
