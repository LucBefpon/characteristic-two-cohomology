import CharTwo.VertexFCellLinear

/-!
# From the polynomial cell to the exact parameter pairing

One polynomial multiplier singles out a chosen nonzero restriction.
After adjoining the constant restriction in a suitable weight, an
iterate of the twisted operator kills every other weight and gives
a power of the highest section. Splitting that section proves the
criterion for all nonzero elements of the actual indexed algebra.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular.Cell

set_option autoImplicit false

variable {ι K B σ : Type} [AddCommMonoid ι] [Field K] [CommRing B] [Algebra K B]
    {E : IndexedAlgebra K B ι} {δ i j : ι} {U : Cell E σ}

/-- All weights admit normalized highest sections, and every polynomial
is a restriction in some weight. -/
structure Full (U : Cell E σ) : Prop where
  highest : ∀ i, ∃ x, U.Pure i x 1
  polynomial : ∀ p, ∃ i x, U.Pure i x p

theorem Full.pad (hu : U.Full) (C : Chamber δ) (i : ι) (n : ℕ) (q : Poly σ K) :
    ∃ (m : ℕ) (j : ι) (z : E.sums), U.Pure j z q ∧ i+j = (key δ)^[n] (m • δ) := by
  obtain ⟨k,y,hy⟩ := hu.polynomial q
  obtain ⟨m,l,hl⟩ := C.clear (i+k) n
  obtain ⟨x,hx⟩ := hu.highest l
  exact ⟨m,k+l,y*x,by simpa only [mul_one] using hy.mul hx,by rw [← add_assoc,hl]⟩

variable [Fintype σ] [CharP K 2] [IsAlgClosed K]

namespace Stable
variable (h : U.Stable δ)

theorem iterate_pure {x : E.sums} {p : Poly σ K} {n : ℕ}
    (hx : U.Pure ((key δ)^[n] i) x p) :
    U.Pure i (iterate h.op n x) (iterate (cartier K σ) n p) := by
  induction n generalizing i with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ,iterate_succ]
    rw [Function.iterate_succ_apply] at hx
    exact h.on_pure (ih hx)

theorem iterate_other {x : E.sums} {p : Poly σ K} {n : ℕ}
    (hx : U.Pure j x p) (hj : ∀ k, j ≠ (key δ)^[n] k) : iterate h.op n x = 0 := by
  apply U.ext
  intro k
  rw [h.read_iterate,hx.other (Ne.symm (hj k)),map_zero,map_zero]

theorem power_of_highest (hu : U.Full) {z : E.sums} (hz : U.Pure δ z 1)
    {x : E.sums} (hx : x ≠ 0) : ∃ (m n : ℕ) (y : E.sums), iterate h.op n (x*y) = z^m := by
  classical
  obtain ⟨i,hi⟩ := Indexed.support_nonempty E hx
  obtain ⟨b,hb⟩ := h.chamber.finite_separation i x.val.coeff.support
  let p := U.read i x
  have hp : p ≠ 0 := fun he => Finsupp.mem_support_iff.mp hi ((U.read_zero _ _).mp he)
  let n := max b p.totalDegree
  have hn : p.totalDegree < 2^n := (le_max_right _ _).trans_lt Nat.lt_two_pow_self
  obtain ⟨q,hq⟩ := cartier_at hp hn
  obtain ⟨m,j,y,hy,he⟩ := hu.pad h.chamber i n q
  refine ⟨m,n,y,?_⟩
  rw [← E.total x]
  rw [Finset.sum_mul,map_sum,Finset.sum_eq_single_of_mem i hi]
  · have ht := (U.incl i (E.component i x)).mul hy
    change U.Pure (i+j) _ (p*q) at ht
    rw [he] at ht
    have hv := h.iterate_pure ht
    rw [hq] at hv
    exact hv.unique (hz.one_pow m)
  intro k hk hki
  refine h.iterate_other ((U.incl k (E.component k x)).mul hy) (fun l hl => ?_)
  exact hki (hb n (le_max_left _ _) k hk _ _ _ he hl).symm

theorem exhaustive [CharP ↥E.sums 2] (hu : U.Full) (hs : U.Small δ) :
    Exhaustive h.op := by
  obtain ⟨z,hz⟩ := hu.highest δ
  obtain ⟨hr,h1⟩ := h.split hs hz
  refine ⟨h.linear,fun x hx => ?_,h1⟩
  obtain ⟨m,n,y,he⟩ := h.power_of_highest hu hz hx
  exact (hr.pow h.linear m).pull h.linear he

include h in
theorem pairing [IsDomain ↥E.sums] (hu : U.Full) (hs : U.Small δ)
    {u : ι → ℤ} (ha : ∀ i j, u (i+j) = u i + u j) (hp : ∀ i, 0 ≤ u i)
    (hc : Free.Connected K (Indexed.pure E u)) {D : ℕ} (hd : u δ = D)
    (hdim : ringKrullDim ↥E.sums = D) : Free.RegularPairing K (Indexed.pure E u) := by
  let : CharP ↥E.sums 2 := CharP.of_ringHom_of_ne_zero (algebraMap K ↥E.sums) 2 (by decide)
  exact FRegular.pairing (Indexed.grading E u ha hp) hc (h.exhaustive hu hs) (h.shift ha hd) hdim

end Stable
end CharTwo.Vertex.FRegular.Cell
