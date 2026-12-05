(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kpage-the-complete-copy-refreshes-the-current-position-and-retains-earlier-cache-words
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-fr-word (if v :v :k) (ts-krd-row head inner) prior)))
 (implies (and (ts-kwalk-entry-p ell pos limit pins prior) (ts-kwalk-binary-sources-p 64 prior) (unsigned-byte-p 40 word)
      (booleanp v) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 512 pins prior))
    (if (equal col pos) (loghead 16 word) (ts-kbus-original v head col inner ell prior))))))
  (equal (getpropc 'ts-kpage-the-first-attention-entry-contains-the-original-trained-key-or-value-for-each-head
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (booleanp v)
    (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (equal (ts-kbus-original v head col inner 0 (ts-mp-state-at 109976 pins prior))
    (if (equal col pos) (loghead 16 (ts-kwalk-model-word (if v :v :k) (ts-krd-row head inner) pos ram tape))
          (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior))))))
  (equal (getpropc 'ts-kpage-a-clock-outside-the-copy-instruction-holds-every-bit-of-that-cache
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env pin prior))))
  (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 8 pc) (not (equal pc (if v 39 38)))
     (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin)) (ts-kcell-bit v b p probe prior)))))
  (equal (getpropc 'ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-kpage-span-p v n pins prior) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior)) (ts-kbus-original v head col inner ell prior))))
  (equal (getpropc 'ts-kpage-the-issued-first-layer-cache-factor-comes-from-the-original-token-history
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-mp-state-at 109976 pins prior)) (tail (nthcdr 109976 pins))
     (at-read (ts-mp-state-at n tail start)) (packet (nthcdr n tail))
     (r (nth 0 packet)) (h (nth 1 packet)) (issue (nth 2 packet))
     (before (ts-row-state-after (ts-row-state-after at-read r) h))
     (env (ts-qn-env issue before)) (word (ts-kpage-reference v head col inner pos ram tape pins prior)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (natp n) (ts-kpage-span-p v n tail start)
      (ts-kbus-read-p v head col inner 0 r h at-read) (ts-qn-bits-p issue) (ts-factor-clock-p (ts-krd-pc v) 2 env)
      (booleanp high) (booleanp v) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner)
      (implies (not (equal col pos)) (unsigned-byte-p 16 (ts-kbus-original v head col inner 0 (ts-mp-state-at 109464 pins prior)))))
    (equal (svex-eval (ts-factor-dsp high nil nil) (ts-factor-rising-env issue (nth 3 packet) before))
      (loghead 36 (logext 16 word))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-cache-from-token-history-events-match)
