(in-package "SV")

(defund fq468-kv-write-shadow-address (layer position head word)
  (+ 227072 (* 9 (+ (* 4096 layer) (* 2 position) head)) word))
