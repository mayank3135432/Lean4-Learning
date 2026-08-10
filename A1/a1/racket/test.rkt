#lang racket

(require rackunit)
(require "main.rkt")

(check-equal? (my-last '(a b c)) 'c "my-last 1")