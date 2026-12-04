(in-package "SV")
(include-book "native-uart-winner-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-public-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defun s14-tape-winner-contacts-high-to-low (n)
   (if (zp n) nil
     (cons (m5d-tap-port-bit "winner" (1- n))
           (s14-tape-winner-contacts-high-to-low (1- n))))))

(local
 (defthmd s14-tape-winner-contacts-have-the-selected-width
   (equal (len (s14-tape-winner-contacts-high-to-low n)) (nfix n))
   :hints (("Goal" :induct (s14-tape-winner-contacts-high-to-low n)
     :in-theory (enable s14-tape-winner-contacts-high-to-low)))))

(local
 (defthmd s14-each-routed-winner-contact-is-present-in-the-fitted-preedge-table
   (implies (and (natp i) (< i 9))
     (svex-lookup (m5d-tap-port-bit "winner" i) (cadr (s14-machine-tables))))
   :hints (("Goal"
     :cases ((equal i 0) (equal i 1) (equal i 2) (equal i 3) (equal i 4)
             (equal i 5) (equal i 6) (equal i 7) (equal i 8))
     :in-theory (union-theories '(natp (:e m5d-tap-port-bit)
                 (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-winner-concatenation-evaluates-its-two-contact-words
   (implies (natp width)
     (equal (svex-eval (svex-call 'concat (list width lo hi)) env)
            (4vec-concat width (svex-eval lo env) (svex-eval hi env))))
   :hints (("Goal" :in-theory (e/d (svex-eval-of-svex-call svex-eval svexlist-eval
                                   svex-kind svex-quote->val svex-apply)
                                  (4vec-concat))))))

(local
 (defthmd s14-packed-fitted-winner-is-the-original-routed-tape-winner
   (implies (and (natp n) (<= n 9))
     (equal (svex-eval (m5d-vg-pack (s14-tape-winner-contacts-high-to-low n))
                       (s14-public-native-base 1 rx prior))
            (m5d-tap-original-winner n prior rx)))
   :hints (("Goal"
     :induct (s14-tape-winner-contacts-high-to-low n)
     :in-theory (union-theories '(s14-tape-winner-contacts-high-to-low
         (:induction s14-tape-winner-contacts-high-to-low) m5d-tap-original-winner
         m5d-kv-board-low m5d-vg-pack s14-tape-winner-contacts-have-the-selected-width
         s14-winner-concatenation-evaluates-its-two-contact-words
         zp nfix natp endp car-cons cdr-cons (:e len) (:e zp) (:e equal)
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory)))
    ("Subgoal *1/2"
      :use ((:instance s14-each-routed-winner-contact-is-present-in-the-fitted-preedge-table (i (1- n)))
            (:instance m5d-vg-probe-is-the-real-low-half-clock-contact
                (rst 1) (name (m5d-tap-port-bit "winner" (1- n)))))
      :do-not '(preprocess)))))

(defthmd s14-actual-uart-winner-is-the-routed-tape-winner
  (equal (svex-env-lookup "winner" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
         (m5d-tap-original-winner 9 prior rx))
  :hints (("Goal"
    :use ((:instance s14-packed-fitted-winner-is-the-original-routed-tape-winner (n 9))
          (:instance s14-physical-uart-winner-is-the-nine-fitted-preedge-contacts
             (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '((:e s14-uart-nine-fitted-winner-contacts)
                     (:e s14-tape-winner-contacts-high-to-low) (:e m5d-vg-pack)
                     (:e natp) (:e <))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
