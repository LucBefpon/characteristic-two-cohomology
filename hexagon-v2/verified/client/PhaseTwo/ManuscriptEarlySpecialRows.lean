import PhaseTwo.ManuscriptEarlyHullMultiplication
import PhaseTwo.ManuscriptEarlyHullSurjection
import PhaseTwo.ManuscriptLateFace

/-! # Lifting all the sections of one weight into a subalgebra -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open PhaseTwo.Manuscript.Hull
open scoped TensorProduct DirectSum
variable {A B C : Type} [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {S : Subalgebra K B}
    {a b : F.P} {m l : ℤ} {x y z w : B}

/-- A single complete section space in the associated graded of S. -/
def Produces (d : F.Data) (X : G.AlgebraAction B) (S : Subalgebra K B) (a : F.P) (x : B) : Prop :=
  ∀ f : d.nabla a, ∃ z ∈ S, Single X.rep (d := d) ⟨a,rfl⟩ x f z

theorem Produces.zero : Produces d X S a 0 :=
  fun f => ⟨0,S.zero_mem,single_zero (d := d) X.rep ⟨a,rfl⟩ f⟩

theorem Produces.smul (h : Produces d X S a x) (c : K) : Produces d X S a (c • x) := by
  intro f
  obtain ⟨z,hz,h⟩ := h f
  refine ⟨c • z,S.smul_mem hz _,Submodule.smul_mem _ _ h.1,fun i g => ?_⟩
  rw [map_smul,h.2]
  split <;> simp only [smul_zero,smul_comm c]

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem produces_top (h : ∀ (a : F.P) (x : B), x ∈ Highest d X.rep a → Produces d X S a x) :
    S = ⊤ := by
  have hl (m : ℤ) : Lifts d X.rep m ⊤ S.toSubmodule := by
    rintro ⟨a,rfl⟩ v _ hv f
    exact h a v hv f
  have H : ∀ n : ℕ, ∀ l : ℤ, l < n → d.W X.rep l ≤ S.toSubmodule := by
    intro n
    induction n with
    | zero =>
      intro l he
      rw [negative red d X.rep (by omega : l < 0)]
      exact bot_le
    | succ n ih =>
      intro l he y hy
      obtain ⟨z,hz,heq⟩ := lift_row red (hl l)
        (rows red d X.rep l ⟨y,hy⟩) (fun _ _ => Submodule.mem_top)
      have hp : y - z.val ∈ d.W X.rep (l-1) := by
        apply (prev_iff (Submodule.sub_mem _ hy z.property)).mpr
        intro i g
        rw [map_sub,← read_rows red i z,heq,read_rows]
        exact sub_self _
      exact sub_add_cancel y z.val ▸ Submodule.add_mem _ (ih _ (by omega) hp) hz
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
  exact H (m.toNat+1) m (by omega) hm

theorem single_mul (i : Label d m) (j : Label d l)
    (v : Highest d X.rep i.val) (u : Highest d X.rep j.val)
    {f : d.nabla i.val} {g : d.nabla j.val}
    (hx : Single X.rep i v.val f x) (hy : Single X.rep j u.val g y) :
    Single X.rep (sumLabel i j) (v.val*u.val) (sectionProduct f g) (x*y) := by
  let p : d.W X.rep m := ⟨x,hx.1⟩
  let q : d.W X.rep l := ⟨y,hy.1⟩
  have he := lemma3_1_multiplicative red (X := X) p q
  rw [inclusion_mk,inclusion_mk,inclusion_mk,single_rows red (v := v) (x := p) hx,
    single_rows red (v := u) (x := q) hy] at he
  have hp : rows red d X.rep _ (d.Wprod X p q) =
      pure (sumLabel i j) (sectionProduct f g) (highestProduct v u) :=
    he.trans (product_pure red i j f g v u)
  refine ⟨d.W_mul X hx.1 hy.1,fun k h => ?_⟩
  change value _ _ _ _ (d.Wprod X p q).val = _
  rw [← read_rows red k (d.Wprod X p q),hp,PhaseTwo.Manuscript.Hull.pure,read_pure]
  rfl

end
end PhaseTwo.Manuscript.Special
