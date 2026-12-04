; Project the retained contents only at cells that the literal prefix defined.
(in-package "SV")

(include-book "native-fetch-reached-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defun s14-two-bank-prefix-induction
     (left right history edge rom prior phase ref marks left-defined right-defined)
   (if (endp history)
       (list prior phase ref marks left-defined right-defined)
     (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins)))
       (s14-two-bank-prefix-induction left right (cdr history) (1+ edge) rom
         (s14-public-native-high prior rst rx)
         (s14-routed-uart-phase-next prior phase rst rx)
         (acl2::m5ds-next pins edge rom ref)
         (s14-original-service-cold-marks-next pins rom ref marks)
         (s14-scratch-service-defined-next left pins rom ref left-defined)
         (s14-scratch-service-defined-next right pins rom ref right-defined))))))

(local
 (defthmd s14-scratch-bank-choice-affects-only-its-defined-row-list
   (b* ((left-out (s14-joint-defined-scratch-prefix left history edge rom prior phase ref marks left-defined))
        (right-out (s14-joint-defined-scratch-prefix right history edge rom prior phase ref marks right-defined)))
     (and (equal (car left-out) (car right-out))
          (equal (cadr left-out) (cadr right-out))
          (equal (caddr left-out) (caddr right-out))
          (equal (cadddr left-out) (cadddr right-out))))
   :hints (("Goal"
     :induct (s14-two-bank-prefix-induction left right history edge rom prior phase ref marks left-defined right-defined)
     :in-theory (union-theories '(s14-joint-defined-scratch-prefix (:induction s14-two-bank-prefix-induction)
           endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-all-storage-banks-observe-one-old-service-and-mark-state
  (let ((left-out (s14-fetch-storage-prefix left history powerup))
        (right-out (s14-fetch-storage-prefix right history powerup)))
    (and (equal (car left-out) (car right-out))
         (equal (cadr left-out) (cadr right-out))
         (equal (caddr left-out) (caddr right-out))
         (equal (cadddr left-out) (cadddr right-out))))
  :hints (("Goal"
    :use ((:instance s14-scratch-bank-choice-affects-only-its-defined-row-list
            (edge 1) (rom (acl2::stories260k-fixed-rom))
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (left-defined nil) (right-defined nil)))
    :in-theory (union-theories '(s14-fetch-storage-prefix) (theory 'minimal-theory)))))

(defthmd s14-reached-old-storage-words-are-the-retained-original-writes
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix bank history powerup))
       (prior (car old)) (ref (caddr old))
       (defined (car (cddddr old)))
       (ram (acl2::tp-get :ram ref))
       (tape (acl2::tp-get :tape ref))
       (layout (assoc-eq bank acl2::*s14-scratch-layout*))
       (frontier (if (acl2::tp-get :plan ref)
                     (acl2::m5d-ordinal-at-clock (m5d-vg-cursor-view prior))
                   (* 320 (nfix (acl2::tp-get :cached ref))))))
    (implies (and layout (natp probe)
                  (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset)))
      (and (implies (and (s14-scratch-logical-rowp (caddr layout) probe)
                         (member-equal probe defined))
             (equal (s14-scratch-stored-row bank probe prior)
                    (s14-scratch-m1-bits bank probe ram rom tape)))
           (implies (m5d-rkv-before q frontier)
             (m5d-rkv-agrees q prior ram))
           (implies (and (natp slot) (< slot (len tape)))
             (equal (m5d-tap-stored-word slot 9 prior) (nth slot tape))))))
  :hints (("Goal"
    :use (s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
          (:instance s14-scratch-defined-words-agree-necc
            (physical (car (s14-fetch-storage-prefix bank history powerup)))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix bank history powerup))))
            (defined (car (cddddr (s14-fetch-storage-prefix bank history powerup))))
            (rom (acl2::stories260k-fixed-rom))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix bank history powerup)))))
          (:instance m5d-rkv-valid-prefix-necc
            (prior (car (s14-fetch-storage-prefix bank history powerup)))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix bank history powerup))))
            (frontier (if (acl2::tp-get :plan (caddr (s14-fetch-storage-prefix bank history powerup)))
                         (acl2::m5d-ordinal-at-clock (m5d-vg-cursor-view
                           (car (s14-fetch-storage-prefix bank history powerup))))
                       (* 320 (nfix (acl2::tp-get :cached (caddr (s14-fetch-storage-prefix bank history powerup))))))))
          (:instance m5d-tap-valid-prefix-necc
            (physical (car (s14-fetch-storage-prefix bank history powerup)))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix bank history powerup))))))
    :in-theory (union-theories '(m5ds-cache-engine-invariant) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
