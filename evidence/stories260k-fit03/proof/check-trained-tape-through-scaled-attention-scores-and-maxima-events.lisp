(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-gt-the-trained-tape-determines-the-scaled-scores-and-head-maxima-at-the-first-layer-exponential-loop
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (ts-gt-end pos)) (next (ts-mp-state-at end pins prior)) (entry (ts-mp-state-at 109976 pins prior)))
 (implies (and (ts-gt-origin pos limit pins prior tape) (ts-atape-prior-keys-p 7 pos 7 pos pins prior)
     (unsigned-byte-p 10 probe) (unsigned-byte-p 3 head))
 (and (equal (ts-ard-word :score probe next)
   (if (<= (loghead 7 probe) pos) (ts-scw-scaled (ts-atape-fold 8 (logtail 7 probe) (loghead 7 probe) pos ram tape pins prior)) (ts-ard-word :score probe entry)))
  (equal (ts-ahead-word :max 48 head next) (ts-gt-max-fold (1+ pos) head pos ram tape pins prior))
  (equal (ts-ahead-word :sum 40 head next) 0)))))
  (equal (getpropc 'ts-gt-at-the-first-token-the-scaled-score-and-signed-maximum-equal-the-trained-self-dot-product
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((next (ts-mp-state-at 111832 pins prior)) (row (logapp 7 0 head))
        (value (ts-cell-ref-scale (ts-atape-self-fold 8 head 0 ram tape))))
 (implies (and (ts-kwalk-tape-entry-p 0 limit pins prior tape) (ts-nc-live-window-p 111832 pins prior) (unsigned-byte-p 3 head))
   (and (equal (logext 40 (ts-ard-word :score row next)) value) (equal (logext 48 (ts-ahead-word :max 48 head next)) value)
        (equal (ts-ahead-word :sum 40 head next) 0)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-through-scaled-attention-scores-and-maxima-events-match)
