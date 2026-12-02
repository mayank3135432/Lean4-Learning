#lang racket

(struct branch (val left right) #:transparent)
(struct leaf (val) #:transparent)

;; --- Constructing a Tree ---
(define my-tree
  (branch 10
          (leaf 5)
          (branch 20 (leaf 15) (leaf 25))))

(define (leaf-sum tree)
  (match tree
    [(leaf v) v]
    [(branch v tl tr) (+ (leaf-sum tl) (leaf-sum tr))]
  )
)

(define (leaf-sum/k tree k)
  (match tree
    [(leaf v) (k v)] ; remove breackets (kv) and you get 5 when `(leaf-sum/k my-tree (lambda (v) v))`
    [(branch v tl tr) (leaf-sum/k tl (lambda (w) (leaf-sum/k tr (lambda (v) (k (+ v w)) ) )
      ))]
  )
)

(leaf-sum my-tree)
(leaf-sum/k my-tree (lambda (v) v))

(define (not20-sum/k tree k)
  (match tree
    [(leaf v)
      (cond [(eq? v 20) 4000] [else (k v)])
    ]
    [(branch vl tl tr) (not20-sum/k tl (lambda (w) (not20-sum/k tr (lambda (v) (k (+ v w)) ) )
      ))]
  )
)

(define tree2
  (branch 10
          (branch 70 (leaf 5) (leaf 20))
          (branch 20 (leaf 25) (leaf 25))))

(not20-sum/k tree2 (lambda (v) v))



