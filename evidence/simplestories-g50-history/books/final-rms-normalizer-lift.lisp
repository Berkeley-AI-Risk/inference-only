(in-package "SV")
(include-book "final-rms-normalizer-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(acl2::set-slow-alist-action nil)
(acl2::set-rewrite-stack-limit 20000)

(define qfn-step-all (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit n-anynz n-cand n-cap n-client n-cycles n-fault n-fitfirst n-fitlen n-fitsrc n-fitzero n-job n-layer n-mem n-rd n-rexp n-ridx n-rlast n-rman n-rows n-samount n-sbad n-scan n-sfault n-sleft n-slow n-sneg n-sresult n-sshifted n-ssource n-sstate n-state n-svalid n-szero o-busy o-donev o-inrdy o-resv o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (qfn-int-o-startrdy o-startrdy)
       (qfn-int-o-inrdy o-inrdy)
       (qfn-int-o-resv o-resv)
       (qfn-int-o-donev o-donev)
       (qfn-int-o-busy o-busy)
       (qfn-int-n-state n-state)
       (qfn-int-n-fitlen n-fitlen)
       (qfn-int-n-fitsrc n-fitsrc)
       (qfn-int-n-fitzero n-fitzero)
       (qfn-int-n-fitfirst n-fitfirst)
       (qfn-int-n-layer n-layer)
       (qfn-int-n-job n-job)
       (qfn-int-n-rows n-rows)
       (qfn-int-n-cap n-cap)
       (qfn-int-n-scan n-scan)
       (qfn-int-n-cand n-cand)
       (qfn-int-n-anynz n-anynz)
       (qfn-int-n-allfit n-allfit)
       (qfn-int-n-client n-client)
       (qfn-int-n-cycles n-cycles)
       (qfn-int-n-mem n-mem h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-int-n-rd n-rd)
       (qfn-int-n-ridx n-ridx)
       (qfn-int-n-rman n-rman)
       (qfn-int-n-rexp n-rexp)
       (qfn-int-n-rlast n-rlast)
       (qfn-int-n-fault n-fault)
       (qfn-int-n-sstate n-sstate)
       (qfn-int-n-svalid n-svalid)
       (qfn-int-n-sresult n-sresult)
       (qfn-int-n-sfault n-sfault)
       (qfn-int-n-ssource n-ssource)
       (qfn-int-n-slow n-slow)
       (qfn-int-n-sshifted n-sshifted)
       (qfn-int-n-samount n-samount)
       (qfn-int-n-sleft n-sleft)
       (qfn-int-n-sneg n-sneg)
       (qfn-int-n-szero n-szero)
       (qfn-int-n-sbad n-sbad)
       (qfn-step-concl h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit n-anynz n-cand n-cap n-client n-cycles n-fault n-fitfirst n-fitlen n-fitsrc n-fitzero n-job n-layer n-mem n-rd n-rexp n-ridx n-rlast n-rman n-rows n-samount n-sbad n-scan n-sfault n-sleft n-slow n-sneg n-sresult n-sshifted n-ssource n-sstate n-state n-svalid n-szero o-busy o-donev o-inrdy o-resv o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(in-theory (disable qfn-step-all))
(encapsulate nil
  (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
  (make-event
   '(def-svtv-generalized-thm qfn-step-svtv-thm-folded
         :svtv qfn-step-run
         :svtv-spec qfn-step-spec
         :input-vars :all
         :output-vars (o-startrdy o-inrdy o-resv o-donev o-busy n-state n-fitlen n-fitsrc n-fitzero n-fitfirst n-layer n-job n-rows n-cap n-scan n-cand n-anynz n-allfit n-client n-cycles n-mem n-rd n-ridx n-rman n-rexp n-rlast n-fault n-sstate n-svalid n-sresult n-sfault n-ssource n-slow n-sshifted n-samount n-sleft n-sneg n-szero n-sbad)
         :unsigned-byte-hyps t
         :no-integerp t
         :override-vars (i-reset-n rst-rise rst-next lock lock-rise clear-rise r-state r-fitlen r-fitsrc r-fitzero r-fitfirst r-layer r-job r-rows r-cap r-scan r-cand r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx r-rman r-rexp r-rlast r-fault r-sstate r-svalid r-sresult r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad h-clear h-startv h-flayer h-inv h-inidx h-inraw h-inexp h-inlast h-resrdy h-donerdy h-upfault)
         :spec-override-vars ()
         :hyp (and (equal lock 1) (equal lock-rise 1) (equal rst-rise i-reset-n) (equal rst-next i-reset-n) (equal clear-rise h-clear) (qfn-range-ok r-state r-rows r-cap r-scan r-rlast))
         :concl (qfn-step-all h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit n-anynz n-cand n-cap n-client n-cycles n-fault n-fitfirst n-fitlen n-fitsrc n-fitzero n-job n-layer n-mem n-rd n-rexp n-ridx n-rlast n-rman n-rows n-samount n-sbad n-scan n-sfault n-sleft n-slow n-sneg n-sresult n-sshifted n-ssource n-sstate n-state n-svalid n-szero o-busy o-donev o-inrdy o-resv o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
         :no-lemmas t
         :hints (("Goal" :use ((:instance qfn-step-svtv-thm))
                  :in-theory '(qfn-step-all)))))
  (value-triple (acl2::cw "~%QFN-STEP-FOLDED proved~%")))
(encapsulate nil
  (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
  (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
  (make-event
   '(def-svtv-to-fsm-thm qfn-step-fsm-thm
     :svtv-spec-thmname qfn-step-svtv-thm-folded
     :eliminate-override-vars :all))
  (value-triple (acl2::cw "~%QFN-STEP-FSM proved~%")))
