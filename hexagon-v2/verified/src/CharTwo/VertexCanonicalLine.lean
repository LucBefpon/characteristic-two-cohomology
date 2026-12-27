import CharTwo.CupCanonical

/-!
# Action on the line of canonical generators

The degree-zero cup piece consists of constants, so every nonzero
canonical generator transforms by a character on points. The character
is trivial on all elements acting trivially on the ring, as follows
by induction on the actual coinduced resolution.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Canonical

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {g : G.Point K} {U : IndexedAlgebra K R ℤ}
    {D : ℕ} {p : ℤ}

theorem action_trivial (h : ∀ x, X.act g x = x) (n : ℕ) (x : I K R n) :
    action X g n x = x := by
  induction n with
  | zero => exact h x
  | succ n ih =>
    apply Canonical.ext
    intro a
    have he := act_inv_apply X g a
    rw [h] at he
    rw [action_at,ih,he]

theorem Graded.omega_trivial (L : Graded U X) (h : ∀ x, X.act g x = x) (w : Omega U D p) :
    L.omegaAction D p g w = w := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := cls_surjective U _ _ x
  change w (L.localAction g⁻¹ D (-p) (cls U _ _ x)) = w (cls U _ _ x)
  have hi (y : R) : X.act g⁻¹ y = y := by rw [← h (X.act g⁻¹ y),act_inv_apply]
  exact congrArg (fun z => w (cls U _ _ z)) (Subtype.ext (action_trivial hi _ x.val))

theorem Generates.line {w : Omega U D p} (hw : Generates w)
    (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) :
    ∃ b : Omega U D p, ∀ z, ∃ c : K, z = c • b := by
  let e := hw.equiv 0
  suffices h : ∃ b : Omega U D (0+p), ∀ z, ∃ c : K, z = c • b by rwa [zero_add] at h
  refine ⟨e ⟨1,U.one⟩,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  obtain ⟨c,hc⟩ := h0 x x.property
  exact ⟨c,by rw [← map_smul]; exact congrArg e (Subtype.ext hc)⟩

/-- The scalar character is only an abstract character of the group of
points. No rationality theorem about infinite coinduced spaces is used. -/
theorem Generates.character {w : Omega U D p} (hw : Generates w) (hn : w ≠ 0)
    (h0 : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) (L : Graded U X) :
    ∃ χ : G.Point K →* K, (∀ g, L.omegaAction D p g w = χ g • w) ∧
      (∀ g, (∀ x, X.act g x = x) → χ g = 1) := by
  obtain ⟨b,hb⟩ := hw.line h0
  obtain ⟨c,hc⟩ := hb w
  have hcn : c ≠ 0 := fun he => hn (by rw [hc,he,zero_smul])
  have hs (g : G.Point K) : ∃ t : K, L.omegaAction D p g w = t • w := by
    obtain ⟨t,ht⟩ := hb (L.omegaAction D p g w)
    exact ⟨t / c,by rw [ht,hc,smul_smul,div_mul_cancel₀ _ hcn]⟩
  choose χ hχ using hs
  let f : G.Point K →* K := {
    toFun := χ
    map_one' := by
      apply smul_left_injective K hn
      dsimp only
      rw [← hχ,map_one,one_smul]
      rfl
    map_mul' := by
      intro g k
      apply smul_left_injective K hn
      dsimp only
      rw [← hχ,map_mul,mul_apply_eq_comp,hχ,map_smul,hχ,smul_smul,mul_comm] }
  refine ⟨f,hχ,fun g hg => ?_⟩
  apply smul_left_injective K hn
  change χ g • w = (1 : K) • w
  rw [← hχ,L.omega_trivial hg,one_smul]

end Canonical

namespace AffineGroup

open Canonical
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)

theorem cup_zero_scalar (x : G.H) (hx : x ∈ G.cupGrading.space 0) :
    ∃ c : K, x = c • (1 : G.H) := by
  change x ∈ G.cupDegree ((0 : ℕ) : ℤ) at hx
  rw [cupDegree_nat] at hx
  obtain ⟨z,hz,rfl⟩ := Bar.mem_degree.mp hx
  refine ⟨z.val [],?_⟩
  rw [← Algebra.algebraMap_eq_smul_one,← AlgHom.commutes (Bar.cls K G.Aug)]
  exact congrArg (Bar.cls K G.Aug) (Subtype.ext (Bar.of_mem_piece_zero hz))

end AffineGroup
end CharTwo
