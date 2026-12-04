; Preserve known words for each ordinary role read by the first FETCH clock.
(in-package "SV")

(include-book "native-joint-reached-ordinary-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-ordinary-roles-read-at-first-clock-p (roles pc)
  (if (endp roles) t
    (and (implies (s14-intake-ordinarily-signed-role-p (s14-role-name (car roles)))
           (member-eq (s14-role-name (car roles)) (s14-operand-fetch-banks-at-age pc 0)))
         (s14-ordinary-roles-read-at-first-clock-p (cdr roles) pc))))

(local
 (defun s14-fitted-program-ordinary-roles-read-at-first-clock-p (n)
   (if (zp n) t
     (let ((pc (1- n)))
       (and (s14-ordinary-roles-read-at-first-clock-p (cadr (nth pc *s14-native-observer-roles*)) pc)
            (s14-fitted-program-ordinary-roles-read-at-first-clock-p pc))))))

(local (assert-event (s14-fitted-program-ordinary-roles-read-at-first-clock-p 104)))

(local
 (defthmd s14-checked-program-has-the-first-clock-roles-at-a-listed-site
   (implies (and (natp pc) (natp n) (< pc n)
                 (s14-fitted-program-ordinary-roles-read-at-first-clock-p n))
     (s14-ordinary-roles-read-at-first-clock-p (cadr (nth pc *s14-native-observer-roles*)) pc))
   :hints (("Goal" :induct (s14-fitted-program-ordinary-roles-read-at-first-clock-p n)
     :in-theory (e/d (s14-fitted-program-ordinary-roles-read-at-first-clock-p)
                     (s14-ordinary-roles-read-at-first-clock-p)))
     ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-qualified-earlier-scalar-clocks-apply-to-each-bank
   (implies (and (member-eq bank banks)
                 (s14-ordinary-fetch-past-scalar-clocks-p banks history powerup))
     (s14-ordinary-fetch-past-scalar-clocks-p (list bank) history powerup))
   :hints (("Goal" :induct (len banks)
     :in-theory (union-theories '((:induction len) s14-ordinary-fetch-past-scalar-clocks-p
            member-equal endp (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local
 (defthmd s14-first-fetch-known-source-words-lift-to-the-ordered-roles
   (b* ((old (s14-fetch-storage-prefix :x history powerup))
        (prior (car old)) (ref (caddr old))
        (pc (nth 2 (m5d-vg-cursor-view prior))))
     (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                   (s14-ordinary-fetch-past-scalar-clocks-p *s14-effect-banks* history powerup)
                   (equal (nfix (acl2::tp-get :age ref)) 0)
                   (s14-ordinary-roles-read-at-first-clock-p roles pc))
       (s14-ordinary-fetch-known-source-cells-p roles prior rx)))
   :hints (("Goal" :induct (len roles)
     :in-theory (union-theories '((:induction len) s14-ordinary-fetch-known-source-cells-p
            s14-ordinary-roles-read-at-first-clock-p endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
     ("Subgoal *1/1"
      :use ((:instance s14-an-ordinary-reached-fetch-has-its-known-original-source-word
               (bank (s14-role-name (car roles))))
            (:instance s14-qualified-earlier-scalar-clocks-apply-to-each-bank
               (banks *s14-effect-banks*) (bank (s14-role-name (car roles)))))
      :in-theory (union-theories '(s14-ordinary-fetch-known-source-cells-p
            s14-ordinary-roles-read-at-first-clock-p s14-intake-ordinarily-signed-role-p
            endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-first-fetch-supplies-known-words-for-every-ordinary-issued-role
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (and (natp pc) (< pc 104)
                  (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (s14-ordinary-fetch-past-scalar-clocks-p *s14-effect-banks* history powerup)
                  (equal (nfix (acl2::tp-get :age ref)) 0))
      (s14-ordinary-fetch-known-source-cells-p roles prior rx)))
  :hints (("Goal"
    :use ((:instance s14-checked-program-has-the-first-clock-roles-at-a-listed-site
             (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
             (n 104))
          (:instance s14-first-fetch-known-source-words-lift-to-the-ordered-roles
             (roles (cadr (nth (nth 2 (m5d-vg-cursor-view
               (car (s14-fetch-storage-prefix :x history powerup)))) *s14-native-observer-roles*)))))
    :in-theory (union-theories '((:e s14-fitted-program-ordinary-roles-read-at-first-clock-p) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-ordinary-fetch-witness-retains-known-words-p (fetch ref)
  (b* (((list entry & & & r0 &) fetch)
       (pc (nth 2 (m5d-vg-cursor-view entry)))
       (age (acl2::tp-get :age ref)))
    (implies (and (acl2::tp-get :plan ref) (member-equal age '(1 2)))
      (s14-ordinary-fetch-known-source-cells-p (cadr (nth pc *s14-native-observer-roles*)) entry r0))))
