#lang racket

(define (fact num)
  (cond
    [(zero? num) 1]
    [else (* num (fact (- num 1)))]
  )
)

#| (fact 4)
(fact 6)
(fact 0)
(fact 1)
 |#
(define (fact/k num k)
  (cond
    [(zero? num) (k 1)]
    [else (fact/k (- num 1) (lambda (v) (k (* num v))))]
  )
)

(fact/k 4 (lambda (v) v))



