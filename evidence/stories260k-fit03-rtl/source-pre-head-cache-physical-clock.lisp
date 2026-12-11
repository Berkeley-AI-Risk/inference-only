(in-package "SV")
(include-book "source-pre-head-cache-observed-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-bus-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-probe-lookup-preserves-the-number-of-cache-contacts
  (equal (len (s03-lookup-equations keys equations)) (len keys))
  :hints (("Goal" :induct (s03-lookup-equations keys equations)))))

(local (defthm s03-output-keys-preserve-the-number-of-cache-contacts
  (equal (len (s03-output-keys paths)) (len paths))
  :hints (("Goal" :induct (s03-output-keys paths)))))

(local (defthmd s03-cache-clock-reads-two-saved-words
  (equal (len (s03-cache-plane-saved-equations prefix)) 2)
  :hints (("Goal"
           :in-theory (enable s03-cache-plane-saved-equations s03-cache-plane-clock-equations
                              s03-compose-sampler-fields s260-child-paths)
           :do-not-induct t))))

(local (defthmd s03-both-words-of-a-two-element-four-state-list-are-four-state-values
  (implies (and (equal (len words) 2) (4veclist-p words))
    (and (4vec-p (car words)) (4vec-p (cadr words))))
  :hints (("Goal"
           :cases ((consp words) (consp (cdr words)))
           :in-theory (enable len 4veclist-p)
           :do-not-induct t))))

(local (defthmd s03-two-evaluated-cache-ports-are-four-state-words
  (implies (equal (len equations) 2)
    (and (4vec-p (car (svexlist-eval equations saved)))
         (4vec-p (cadr (svexlist-eval equations saved)))))
  :hints (("Goal"
           :use ((:instance len-of-svexlist-eval (x equations) (env saved))
                 (:instance s03-both-words-of-a-two-element-four-state-list-are-four-state-values
                            (words (svexlist-eval equations saved))))
           :in-theory (union-theories '(return-type-of-svexlist-eval.vals) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-prior-cache-state-contains-four-state-ram-and-register-values
  (let ((old (s03-cache-plane-saved-words prefix prior)))
    (and (4vec-p (car old)) (4vec-p (cadr old))))
  :hints (("Goal"
           :use (s03-cache-clock-reads-two-saved-words
                 (:instance s03-two-evaluated-cache-ports-are-four-state-words
                            (equations (s03-cache-plane-saved-equations prefix)) (saved prior)))
           :in-theory (union-theories '(s03-cache-plane-saved-words) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-typed-primitive-ports-update-the-addressed-cache-bits
  (let ((out (s260-plane-values (list wp rp wa ra (4vec-part-select bit 1 result) q ram))))
    (implies (and (natp bit) (unsigned-byte-p 14 idx) (bitp wp) (bitp rp) (4vec-p q) (4vec-p ram)
                  (implies (equal wp 1) (unsigned-byte-p 14 wa))
                  (implies (equal rp 1) (unsigned-byte-p 14 ra)))
      (and (equal (4vec-part-select idx 1 (car out))
                  (if (and (equal wp 1) (equal idx wa))
                      (4vec-part-select bit 1 result)
                    (4vec-part-select idx 1 ram)))
           (equal (4vec-part-select 0 1 (cadr out))
                  (if (equal rp 1) (4vec-part-select ra 1 ram)
                    (4vec-part-select 0 1 q))))))
  :hints (("Goal"
           :use ((:instance s260-plane-state-from-input-values
                            (we wp) (re rp) (d (4vec-part-select bit 1 result)))
                 (:instance s260-cache-bit-frame (we wp) (d (4vec-part-select bit 1 result))))
           :in-theory (union-theories '(s260-plane-read-bit s260-select-bit-twice
                                        4vec-p-of-4vec-part-select (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-grounded-cache-bus-updates-the-plane-bit-and-reads-the-old-bit
  (b* ((out (s260-plane-values
              (append (take 5 (svexlist-eval (s03-cache-plane-bus-recipe prefix)
                                (pairlis$ *s03-cache-plane-bus-keys* (list we re wa ra result q))))
                      (list q ram))))
       (half (nth 2 prefix)) (bit (nth 4 prefix))
       (wp (s03-cache-plane-half-enabled we wa half)) (rp (s03-cache-plane-half-enabled re ra half)))
    (implies (and (member-equal prefix (s260-cache-planes)) (unsigned-byte-p 14 idx)
                  (bitp we) (bitp re) (4vec-p q) (4vec-p ram)
                  (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (implies (equal re 1) (unsigned-byte-p 15 ra)))
      (and (equal (4vec-part-select idx 1 (car out))
                  (if (and (equal wp 1) (equal idx (loghead 14 wa)))
                      (4vec-part-select bit 1 result)
                    (4vec-part-select idx 1 ram)))
           (equal (4vec-part-select 0 1 (cadr out))
                  (if (equal rp 1) (4vec-part-select (loghead 14 ra) 1 ram)
                    (4vec-part-select 0 1 q))))))
  :hints (("Goal"
           :use (s03-the-configured-cache-bus-splits-active-addresses-and-extracts-the-write-data-bit
                 s03-a-released-cache-plane-has-a-binary-half-and-a-word-bit
                 (:instance s03-the-typed-primitive-ports-update-the-addressed-cache-bits
                            (wp (s03-cache-plane-half-enabled we wa (nth 2 prefix)))
                            (rp (s03-cache-plane-half-enabled re ra (nth 2 prefix)))
                            (wa (4vec-concat 14 wa 0)) (ra (4vec-concat 14 ra 0))
                            (bit (nth 4 prefix))))
           :in-theory (union-theories '(binary-append car-cons cdr-cons unsigned-byte-p integer-range-p natp
                                        (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-configured-cache-clock-reads-old-data-and-only-writes-the-addressed-plane-bit
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv next & &) (s03-configured-source-edge prior pins common))
       (bank (if (s03-cache-plane-is-key-p prefix) :kc :vc))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (result (s03-head-contact "result" pre))
       ((list ram q) (s03-cache-plane-saved-words prefix prior))
       ((list new-ram new-q) (s03-cache-plane-saved-words prefix next))
       (half (nth 2 prefix))
       (bit (nth 4 prefix))
       (wp (s03-cache-plane-half-enabled we wa half))
       (rp (s03-cache-plane-half-enabled re ra half)))
    (implies (and (member-equal prefix (s260-cache-planes)) (unsigned-byte-p 14 idx)
                  (bitp we) (bitp re)
                  (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (implies (equal re 1) (unsigned-byte-p 15 ra)))
      (and (equal (4vec-part-select idx 1 new-ram)
                  (if (and (equal wp 1) (equal idx (loghead 14 wa)))
                      (4vec-part-select bit 1 result)
                    (4vec-part-select idx 1 ram)))
           (equal (4vec-part-select 0 1 new-q)
                  (if (equal rp 1) (4vec-part-select (loghead 14 ra) 1 ram)
                    (4vec-part-select 0 1 q))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-configured-cache-clock-updates-saved-plane-state-from-the-core-bus
                 s03-the-prior-cache-state-contains-four-state-ram-and-register-values
                 (:instance s03-a-grounded-cache-bus-updates-the-plane-bit-and-reads-the-old-bit
                            (we (caddr (s03-pre-head-cache-controls (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (re (car (s03-pre-head-cache-controls (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (wa (cadddr (s03-pre-head-cache-controls (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (ra (cadr (s03-pre-head-cache-controls (if (s03-cache-plane-is-key-p prefix) :kc :vc)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (result (s03-head-contact "result"
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                            (q (cadr (s03-cache-plane-saved-words prefix prior)))
                            (ram (car (s03-cache-plane-saved-words prefix prior)))))
           :in-theory (union-theories '(s03-cache-plane-bus-observations) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
