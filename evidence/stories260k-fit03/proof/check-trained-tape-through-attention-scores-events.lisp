(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-atape-the-original-tape-and-retained-keys-determine-the-complete-first-layer-score-matrix
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at (+ 109976 (ts-awalk-span pos)) pins prior)) (entry (ts-mp-state-at 109976 pins prior)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
     (unsigned-byte-p 10 probe) (ts-atape-prior-keys-p 7 pos 7 pos pins prior))
   (equal (ts-ard-word :score probe out)
     (if (<= (loghead 7 probe) pos) (ts-atape-fold 8 (logtail 7 probe) (loghead 7 probe) pos ram tape pins prior) (ts-ard-word :score probe entry))))))
  (equal (getpropc 'ts-atape-at-the-first-token-all-eight-heads-reach-their-trained-scores-with-no-initial-cache-or-score-premise
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 110680 pins prior)) (entry (ts-mp-state-at 109976 pins prior)))
 (implies (and (ts-kwalk-tape-entry-p 0 limit pins prior tape) (ts-nc-live-window-p 110680 pins prior) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe out)
     (if (equal (loghead 7 probe) 0) (ts-atape-self-fold 8 (logtail 7 probe) 0 ram tape) (ts-ard-word :score probe entry))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-through-attention-scores-events-match)
