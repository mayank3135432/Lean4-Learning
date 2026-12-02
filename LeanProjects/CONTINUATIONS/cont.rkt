#lang racket


(+ 1 (call/cc (lambda (k) 10)))

(+ 1 (call/cc (lambda (k) (k 4)))) ; returns 5
; 4 : a
; k : a -> False
; lambda (k) (k 4) : ~a -> False == ~~a

; (call/cc (lambda (k) (k 4))) : a

; call/cc : ~~a -> a Double NEGATION

(+ 1 (call/cc (lambda (k) + 3 (k 4))))

;;--(call/cc (lambda (k) + 3 (k 4))) -- 4

(define (ANDlist lst)
  (cond
    [(empty? lst) #t]
    [else (and (first lst) (ANDlist (rest lst)))]
  )
)

(ANDlist '(#t #t #f))

(zero? 3)
