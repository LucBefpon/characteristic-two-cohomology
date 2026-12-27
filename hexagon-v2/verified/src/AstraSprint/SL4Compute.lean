import CharTwo.ExampleG2SL4Cohomology

/-!
Sparse elimination for the Chevalley model of g₂. Each list is a sum of monomials
with coefficient one in characteristic two. Kronecker exponents use radix six,
which suffices through degree five. All computations are by kernel reduction.
-/

namespace CharTwo.AstraSprint.SL4
set_option autoImplicit false

abbrev Row := List ℕ

/-- Merge two sparse sums, cancelling equal entries. Even the fallback is a sum. -/
def plus : ℕ → Row → Row → Row
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
    if x < y then x :: plus n xs (y :: ys)
    else if y < x then y :: plus n (x :: xs) ys
    else plus n xs ys

inductive Pivots
  | empty
  | node (left : Pivots) (i : ℕ) (xs : Row) (right : Pivots)

open Pivots

def find : Pivots → ℕ → Option Row
  | empty, _ => none
  | node l y ys r, x =>
    if x < y then find l x
    else if y < x then find r x
    else some ys

def put : Pivots → ℕ → Row → Pivots
  | empty, x, xs => node empty x xs empty
  | node l y ys r, x, xs =>
    if x < y then node (put l x xs) y ys r
    else node l y ys (put r x xs)

def reduce (t : Pivots) : ℕ → Row → Row
  | 0, xs => xs
  | _+1, [] => []
  | n+1, x :: xs =>
    match find t x with
    | none => x :: xs
    | some ys => reduce t n (plus 100 xs ys)

def insertRow (t : Pivots) (v : Row) : Pivots :=
  match reduce t 100 v with
  | [] => t
  | x :: xs => put t x xs

def rows : Pivots → List Row → List Row
  | empty, rs => rs
  | node l y ys r, rs => rows l ((y :: ys) :: rows r rs)

def check : ℕ → List Row → Bool
  | _, [] => true
  | _, [] :: _ => false
  | lo, (x :: xs) :: rs =>
    decide (lo ≤ x) && xs.all (fun y => decide (x < y)) && check (x+1) rs

def echelon (rs : List Row) : List Row := rows (rs.foldl insertRow empty) []

def countRank (rs : List Row) : ℕ :=
  let s := echelon rs
  if check 0 s then s.length else 0

abbrev Letter := Fin 14

def place (i : Letter) : ℕ := 6 ^ i.val

def prepend (f : List Letter → List (List Letter)) : List Letter → List (List Letter)
  | [] => []
  | i :: is => ((f (i :: is)).map (i :: ·)) ++ prepend f is

def combinations : ℕ → List Letter → List (List Letter)
  | 0 => fun _ => [[]]
  | q+1 => prepend (combinations q)

def monCode : List Letter → ℕ
  | [] => 0
  | i :: w => place i + monCode w

def raw (k : Letter) : Row :=
  (if k.val < 2 then [place k + place k] else []) ++
  (List.finRange 14).flatMap fun j => (List.finRange 14).flatMap fun i =>
    if i < j ∧ CharTwo.G2SL4.g2StructB i j k then [place i + place j] else []

def table (k : Letter) : Row := (raw k).insertionSort (· ≤ ·)

def derivCode : List Letter → Row
  | [] => []
  | i :: w => plus 100 ((derivCode w).map (place i + ·)) ((table i).map (monCode w + ·))

def alphabet : List Letter := [7,2,12,3,0,6,11,9,4,10,5,13,1,8]

def sourceRank (q : ℕ) : ℕ := countRank ((combinations q alphabet).map fun w => [monCode w])

def derivRank (q : ℕ) : ℕ := countRank ((combinations q alphabet).map derivCode)

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem source_one : sourceRank 1 = 14 := by decide +kernel

theorem source_two : sourceRank 2 = 105 := by decide +kernel

theorem source_three : sourceRank 3 = 560 := by decide +kernel

theorem source_four : sourceRank 4 = 2380 := by decide +kernel

theorem check_two : derivRank 2 = 70 := by decide +kernel

theorem check_four : derivRank 4 = 1722 := by decide +kernel

end CharTwo.AstraSprint.SL4
