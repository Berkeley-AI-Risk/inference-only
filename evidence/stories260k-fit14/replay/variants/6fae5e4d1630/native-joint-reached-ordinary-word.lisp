; The same reached FETCH which selects a bank also supplies its known old word.
(in-package "SV")

(include-book "native-ordinary-fetch-clock-inputs" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-ordinary-source-words" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-ordinary-fetch-hold" :dir :fit14-ordinary-hold :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-an-ordinary-reached-fetch-has-its-known-original-source-word
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-intake-ordinarily-signed-role-p bank)
                  (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (s14-ordinary-fetch-past-scalar-clocks-p (list bank) history powerup)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age)))
      (unsigned-byte-p (s14-ordinary-source-width bank) (s14-intake-read-source bank prior rx))))
  :hints (("Goal"
    :cases ((assoc-eq bank acl2::*s14-scratch-layout*))
    :use (s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-reached-ordinary-fetch-scratch-selects-the-defined-literal-row
          s14-reached-ordinary-fetch-scalar-selects-the-marked-literal-cell
          s14-marked-reached-scalar-source-is-the-original-known-word
          (:instance s14-all-storage-banks-observe-one-old-service-and-mark-state
             (left :x) (right bank))
          (:instance s14-actual-scratch-invariant-from-reset-needs-only-the-shared-clock-and-data-conditions
             (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape (caddr
               (s14-fetch-storage-prefix :x history powerup))))
             (probe (s14-flat-address (acl2::tp-address
               (s14-ordinary-clock-argument bank (nth 2 (m5d-vg-cursor-view
                 (car (s14-fetch-storage-prefix :x history powerup)))))
               (cadr (acl2::s14-cold-current-decode (caddr (s14-fetch-storage-prefix :x history powerup))))))))
          (:instance s14-defined-scratch-read-samples-the-original-known-word
             (arg (s14-ordinary-clock-argument bank (nth 2 (m5d-vg-cursor-view
               (car (s14-fetch-storage-prefix :x history powerup))))))
             (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
             (prior (car (s14-fetch-storage-prefix :x history powerup)))
             (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
             (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
             (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
             (defined (car (cddddr (s14-fetch-storage-prefix bank history powerup))))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p
         s14-ordinary-fetch-past-scalar-clocks-p s14-fetch-storage-prefix
         posp natp (:e endp) (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
