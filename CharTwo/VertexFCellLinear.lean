import CharTwo.VertexFCell
import CharTwo.VertexFPairing

/-!
# Cartier linearity on the Cartan algebra

The coefficient operator is Frobenius-linear on the full indexed
algebra, including products crossing a wall of the dominant chamber.
A single weight-δ polynomial p with Cartier image 1 and p² in the same
restriction space splits the highest section in two iterations.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular.Cell

set_option autoImplicit false

variable {ι K B σ : Type} [AddCommMonoid ι] [Field K] [CommRing B] [Algebra K B]
    {E : IndexedAlgebra K B ι} {δ i j : ι} {U : Cell E σ}
    [Fintype σ] [CharP K 2] [IsAlgClosed K]

/-- The two low-weight restrictions needed to split the highest section. -/
def Small (U : Cell E σ) (δ : ι) : Prop :=
  ∃ (p : Poly σ K) (a b : E.sums), U.Pure δ a p ∧ U.Pure δ b (p^2) ∧ cartier K σ p = 1

namespace Stable
variable (h : U.Stable δ) {x y : E.sums} {p q : Poly σ K}

theorem pure_square (hx : U.Pure i x p) (hy : U.Pure j y q) :
    h.op (x^2*y) = x*h.op y := by
  have hm : U.Pure ((i+i)+j) (x^2*y) (p^2*q) := by
    rw [pow_two,pow_two]
    exact (hx.mul hx).mul hy
  by_cases hj : ∃ l, j = key δ l
  · obtain ⟨l,rfl⟩ := hj
    rw [show (i+i)+key δ l = key δ (i+l) by unfold key;ac_rfl] at hm
    have ht := h.on_pure hm
    rw [cartier_mul] at ht
    exact ht.unique (hx.mul (h.on_pure hy))
  rw [h.off_pure hy hj,mul_zero]
  by_cases hk : ∃ k, (i+i)+j = key δ k
  · obtain ⟨k,hk⟩ := hk
    obtain ⟨u,rfl,rfl⟩ := hy
    rw [hk] at hm
    have ht := h.on_pure hm
    rw [cartier_mul,h.missing _ _ _ hk hj u,mul_zero] at ht
    exact ht.unique (U.zero k)
  exact h.off_pure hm hk

theorem linear [CharP ↥E.sums 2] : FLinear 1 h.op := by
  intro x y
  rw [pow_one]
  induction x using E.induction with
  | zero => rw [zero_pow (by decide : 2 ≠ 0),zero_mul,map_zero,zero_mul]
  | add x z hx hz =>
    have he : (x+z)^2 = x^2+z^2 := map_add (frobenius _ 2) _ _
    rw [he,add_mul,map_add,hx,hz,add_mul]
  | hom i u =>
    induction y using E.induction with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,mul_add]
    | hom j v => exact h.pure_square (U.incl i u) (U.incl j v)

theorem shift {u : ι → ℤ} (hu : ∀ i j, u (i+j) = u i + u j) {D : ℕ} (hd : u δ = D) :
    Shift (Indexed.pure E u) D h.op := by
  have he (i : ι) : u (key δ i) = 2 * u i + D := by
    rw [key,hu,hu,hd];omega
  intro q x hx hn
  obtain ⟨i,hi⟩ := Indexed.support_nonempty E hn
  have hq : u (key δ i) = q := by
    by_contra! hq
    have hz := (U.read_zero i (h.op x)).mp (by
      rw [h.read_op,(U.read_zero _ _).mpr (hx _ hq),map_zero])
    exact Finsupp.mem_support_iff.mp hi hz
  refine ⟨u i,fun j hj => ?_,hq.symm.trans (he i)⟩
  apply (U.read_zero _ _).mp
  rw [h.read_op,(U.read_zero _ _).mpr (hx _ ?_),map_zero]
  rw [he,← hq,he]
  omega

theorem split (hs : U.Small δ) {z : E.sums} (hz : U.Pure δ z 1) :
    Reaches h.op z ∧ ∃ x, h.op x = 1 := by
  obtain ⟨p,a,b,ha,hb,hp⟩ := hs
  have h1 : h.op a = 1 := by
    have he : U.Pure (key δ 0) a p := by simpa only [key,add_zero] using ha
    have hm := h.on_pure he
    rw [hp] at hm
    exact hm.unique U.unit
  have hab := hz.mul hb
  rw [one_mul,pow_two] at hab
  have h2 : z*b = a*a := hab.unique (ha.mul ha)
  refine ⟨⟨2,b*a,?_⟩,a,h1⟩
  rw [← mul_assoc,h2,← pow_two,show (2:ℕ) = 1+1 from rfl,iterate_succ]
  change h.op (h.op (a^2*a)) = 1
  rw [h.pure_square ha ha,h1,mul_one,h1]

end Stable
end CharTwo.Vertex.FRegular.Cell
