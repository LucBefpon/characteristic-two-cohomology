import CharTwo.BarRaw

/-! Isolating a single adjacent product of the bar differential. -/
namespace CharTwo.Bar.Raw
noncomputable section
variable {K V α : Type*} [Field K] [NonUnitalRing V]

theorem d_zero_of_merges (u : α → V) (f : List V → K) (w : List α)
    (h : ∀ p a b s, w = p ++ a :: b :: s →
      f (p.map u ++ u a * u b :: s.map u) = 0) : d f (w.map u) = 0 := by
  induction w generalizing f with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, d_cons, ih (shift (u a) f) (by
      intro p x y s he
      exact h (a :: p) x y s (by rw [he]; rfl)), zero_add]
    cases w with
    | nil => rfl
    | cons b s => exact h [] a b s rfl

/-- A distinguished cut splits the adjacent products into the
two internal sums and the one product crossing the cut. -/
theorem d_at_cut (f : List V → K) (p : List V) (x y : V) (s : List V) :
    d f (p ++ x :: y :: s) =
      d (fun l => f (l ++ y :: s)) (p ++ [x]) + f (p ++ x * y :: s) +
        d (fun l => f ((p ++ [x]) ++ l)) (y :: s) := by
  induction p generalizing f with
  | nil =>
    change d f (x :: y :: s) =
      d (fun l => f (l ++ y :: s)) [x] + f (x * y :: s) + d (shift x f) (y :: s)
    rw [d_cons, d_cons x (fun l => f (l ++ y :: s)), d_nil, prepend_nil,
      prepend_cons, zero_add, zero_add, add_comm]
  | cons z p ih =>
    rw [List.cons_append, d_cons, ih, List.cons_append, d_cons z (fun l => f (l ++ y :: s))]
    have hp : prepend z f (p ++ x :: y :: s) =
        prepend z (fun l => f (l ++ y :: s)) (p ++ [x]) := by cases p <;> simp
    rw [hp]
    change (d (fun l => shift z f (l ++ y :: s)) (p ++ [x]) +
          shift z f (p ++ x * y :: s) +
          d (fun l => shift z f ((p ++ [x]) ++ l)) (y :: s)) +
          prepend z (fun l => f (l ++ y :: s)) (p ++ [x]) =
      d (fun l => shift z f (l ++ y :: s)) (p ++ [x]) +
          prepend z (fun l => f (l ++ y :: s)) (p ++ [x]) +
          shift z f (p ++ x * y :: s) +
          d (fun l => shift z f ((p ++ [x]) ++ l)) (y :: s)
    ring

end
end CharTwo.Bar.Raw
