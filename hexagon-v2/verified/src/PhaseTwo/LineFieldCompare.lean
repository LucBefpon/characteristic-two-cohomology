import PhaseTwo.LineFieldTransfer

/-! # Comparison of the polynomial partner with integration on an overfield -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable {ψ : (additiveLine L).Hom (G.extendField L)}
    (hψ : Canonical (red.extendField L) (extendNull red L x) ψ)

include hψ in
theorem compare_value {q : G.Involutions →ₐ[K] K[X]} (h : Paired red (ray x) q)
    (b : G.Involutions) :
    (q b).map (algebraMap K L) = pathPoint ψ (G.scalarI L b) := by
  apply sq_injective L
  rw [← Polynomial.map_pow,← h.forward_eq,ray_map red L,forward_field,
    Paired.forward_eq hψ]

include hψ in
theorem compare_pull {φ : (additiveLine K).Hom G} (h : Canonical red x φ) (a : A) :
    (φ.pull a).map (algebraMap K L) = ψ.pull ((1 : L) ⊗ₜ[K] a) := by
  have he := compare_value red x L hψ h (Inversion.restrict G.σ a)
  rw [G.scalarI_restrict,path_restrict,path_restrict] at he
  exact he

theorem hom_of_partner {q : G.Involutions →ₐ[K] K[X]} (h : Paired red (ray x) q) :
    ∃ φ : (additiveLine K).Hom G, pathPoint φ = q := by
  let E := AlgebraicClosure K
  obtain ⟨u,hu,_⟩ := canonical_closed (red.extendField E) (extendNull red E x)
  let p := q.comp (Inversion.restrict G.σ)
  have hp (a : A) : (p a).map (algebraMap K E) = u.pull ((1 : E) ⊗ₜ[K] a) := by
    have he := compare_value red x E hu h (Inversion.restrict G.σ a)
    rw [G.scalarI_restrict,path_restrict] at he
    exact he
  obtain ⟨φ,hφ⟩ := descends hp
  refine ⟨φ,AlgHom.ext fun b => ?_⟩
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  exact DFunLike.congr_fun hφ a

theorem canonical_partner_iff :
    (∃! φ, Canonical red x φ) ↔ ∃! q, Paired red (ray x) q := by
  constructor
  · rintro ⟨φ,h,_⟩
    exact ⟨pathPoint φ,h,fun _ e => e.right h⟩
  rintro ⟨q,h,_⟩
  obtain ⟨φ,rfl⟩ := hom_of_partner red x h
  exact ⟨φ,h,fun _ e => unique red x e h⟩

theorem canonical_squares :
    (∃! φ, Canonical red x φ) ↔ ∀ b, ∃ p : K[X], p^2 = ray x (forward red b) :=
  (canonical_partner_iff red x).trans (group_exists red _)

end
end PhaseTwo.LineField
