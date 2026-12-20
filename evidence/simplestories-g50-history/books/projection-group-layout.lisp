(in-package "SV")

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-fixed-projection-groups (job)
  (case job ((0 3 6) 4) ((1 2) 2) ((4 5) 11) (7 63) (otherwise 0)))

(defund fq468-fixed-projection-columns (job)
  (cond ((equal job 6) 682)
        ((< 0 (fq468-fixed-projection-groups job)) 256)
        (t 0)))

(defund fq468-fixed-projection-descriptor-p (layer job group)
  (and (natp group) (< group (fq468-fixed-projection-groups job))
       (if (equal job 7) (equal layer 7) (and (natp layer) (< layer 6)))))

(defund fq468-fixed-projection-lanes (job group)
  (if (equal (+ 1 group) (fq468-fixed-projection-groups job))
      (case job ((4 5) 42) (7 51) (otherwise 64))
    64))

(defund fq468-fixed-projection-weight-words (job)
  (cond ((equal job 6) 1705)
        ((< 0 (fq468-fixed-projection-groups job)) 640)
        (t 0)))

(defund fq468-fixed-projection-weight-base (layer job group)
  (if (equal job 7)
      (+ 171480 (* 640 group))
    (+ (* 28580 layer)
       (case job (0 0) (1 2560) (2 3840) (3 5120) (4 7680) (5 14720) (6 21760) (otherwise 0))
       (* (fq468-fixed-projection-weight-words job) group))))

(defund fq468-fixed-projection-meta-base (layer job group)
  (+ 211920 (* 8 group)
     (if (equal job 7) 1824
       (+ (* 304 layer)
          (case job (0 0) (1 32) (2 48) (3 64) (4 96) (5 184) (6 272) (otherwise 0))))))

(defthm fq468-fixed-projection-regions-fit-the-model-service
  (let ((weights (fq468-fixed-projection-weight-base layer job group))
        (meta (fq468-fixed-projection-meta-base layer job group)))
    (implies (fq468-fixed-projection-descriptor-p layer job group)
             (and (natp weights) (<= (+ weights (fq468-fixed-projection-weight-words job)) 211800)
                  (<= 211920 meta) (<= (+ meta 8) 214248))))
  :hints (("Goal" :in-theory (enable fq468-fixed-projection-descriptor-p fq468-fixed-projection-groups
                                     fq468-fixed-projection-weight-base fq468-fixed-projection-weight-words
                                     fq468-fixed-projection-meta-base)))
  :rule-classes nil)

(defthm fq468-fixed-projection-stripe-count-matches-packed-weight-words
  (implies (fq468-fixed-projection-descriptor-p layer job group)
           (equal (* 640 (fq468-fixed-projection-columns job))
                  (* 256 (fq468-fixed-projection-weight-words job))))
  :hints (("Goal" :in-theory (enable fq468-fixed-projection-descriptor-p fq468-fixed-projection-groups
                                     fq468-fixed-projection-columns fq468-fixed-projection-weight-words)))
  :rule-classes nil)

(defthm fq468-fixed-projection-ordered-groups-have-disjoint-regions
  (implies (and (fq468-fixed-projection-descriptor-p layer-a job-a group-a)
                (fq468-fixed-projection-descriptor-p layer-b job-b group-b)
                (or (< layer-a layer-b)
                    (and (equal layer-a layer-b)
                         (or (< job-a job-b) (and (equal job-a job-b) (< group-a group-b))))))
           (and (<= (+ (fq468-fixed-projection-weight-base layer-a job-a group-a)
                       (fq468-fixed-projection-weight-words job-a))
                    (fq468-fixed-projection-weight-base layer-b job-b group-b))
                (<= (+ (fq468-fixed-projection-meta-base layer-a job-a group-a) 8)
                    (fq468-fixed-projection-meta-base layer-b job-b group-b))))
  :hints (("Goal" :in-theory (enable fq468-fixed-projection-descriptor-p fq468-fixed-projection-groups
                                     fq468-fixed-projection-weight-base fq468-fixed-projection-weight-words
                                     fq468-fixed-projection-meta-base)
           :do-not-induct t))
  :rule-classes nil)
