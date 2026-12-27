import CharTwo.VertexRationalB
import CharTwo.VertexSchemeBorelCharacter

/-!
# Theorem B using the torus and both Borels as group schemes

The unipotent radical can equivalently be specified as the common
kernel of all characters. Weights on the torus and the character on
the opposite Borel are the actual Laurent monomials in its split
coordinates. The formal statements here apply to arbitrary test rings.
-/
namespace CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B S M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

theorem weight_laurent [Infinite K] (V : G.Representation M) (a : F.P) (x : M) :
    x ∈ d.weight V a ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
        V.onTest S ((Hull.incl F.T.τ.range).point ((F.T.chartEquiv S).symm t)) (1 ⊗ₜ[K] x) =
          ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x := by
  rw [d.weight_test]
  constructor
  · intro h S _ _ t
    rw [h S,GroupLike.value,F.T.chartOn_eval]
    change ((∏ i, F.T.chartEquiv S ((F.T.chartEquiv S).symm t) i ^ a i : Sˣ) : S) ⊗ₜ[K] x = _
    rw [MulEquiv.apply_symm_apply]
  intro h S _ _ t
  have he := h S (F.T.chartEquiv S t)
  rw [MulEquiv.symm_apply_apply] at he
  rw [GroupLike.value,F.T.chartOn_eval]
  exact he

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (X : G.AlgebraAction B)

include d red in
theorem upper_common_kernel (x : B) :
    x ∈ X.upperFixed F ↔ ∀ (S : Type) [CommRing S] [Algebra K S]
      (p : B →ₐ[K] S) (b : (Hull.scheme F.plus).Point S),
        (∀ χ : (Hull.scheme F.plus).NaturalCharacter, χ.hom S b = 1) →
          X.point p ((Hull.incl F.plus).point b) x = p x := by
  rw [d.upper_test red]
  constructor
  · intro h S _ _ p b hb
    obtain ⟨u,rfl⟩ := (Torus.common_kernel (d.halves red).1 b).mpr hb
    exact h S p u
  intro h S _ _ p u
  exact h S p ((Torus.risingInto (d.halves red).1).point u)
    ((Torus.common_kernel (d.halves red).1 _).mp ⟨u,rfl⟩)

theorem borelCharacter_pull (a : F.P) :
    d.borelCharacter red a =
      (Torus.schemeProjection (d.halves red).2).pull (F.T.characterCoord a) := by
  apply Hull.equality_of_members
  intro b
  rw [d.borelCharacter_eval,←Hom.point_eval]
  have he := Torus.schemeProjection_ground (d.halves red).2 b
  have h : (Torus.schemeProjection (d.halves red).2).point (Hull.member F.minus b.property) =
      F.T.chartPoint (Torus.projection (d.halves red).2 b) := Hull.point_inj _ he
  rw [h,F.T.chartPoint_eval]
  rfl

theorem borelCharacter_laurent (a : F.P) (b : (Hull.scheme F.minus).Point S) :
    (d.borelCharacter_groupLike red a).character S b =
      ∏ i, F.T.chartEquiv S ((Torus.schemeProjection (d.halves red).2).point b) i ^ a i := by
  apply Units.ext
  rw [GroupLike.value,d.borelCharacter_pull,←Hom.point_eval]
  exact F.T.chartOn_eval _ a

theorem borelCharacter_unique (a : F.P) (χ : (Hull.scheme F.minus).NaturalCharacter)
    (ht : ∀ (S : Type) [CommRing S] [Algebra K S] (t : (Hull.scheme F.T.τ.range).Point S),
      χ.hom S ((Torus.torusInto (d.halves red).2).point t) = ∏ i, F.T.chartEquiv S t i ^ a i)
    (b : (Hull.scheme F.minus).Point S) :
    χ.hom S b = (d.borelCharacter_groupLike red a).character S b := by
  obtain ⟨⟨t,u⟩,rfl⟩ := (Torus.schemeProjection_split (S := S) (d.halves red).2).surjective b
  have he : χ.hom S ((Torus.risingInto (d.halves red).2).point u) = 1 :=
    Torus.rising_character (χ.pullback (Torus.risingInto (d.halves red).2)) u
  rw [d.borelCharacter_laurent,map_mul,he,mul_one,ht S,map_mul,Torus.schemeProjection_torus,
    Torus.schemeProjection_rising,mul_one]

theorem nabla_laurent (a : F.P) (z : A) :
    G.regular z ∈ d.nabla a ↔
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (b : (Hull.scheme F.minus).Point S),
        (g*((Hull.incl F.minus).point b)⁻¹).eval z =
          ((∏ i, F.T.chartEquiv S ((Torus.schemeProjection (d.halves red).2).point b) i ^
            a i : Sˣ) : S) * g.eval z := by
  rw [d.nabla_scheme red a]
  simp only [d.borelCharacter_laurent]

include red in
theorem nabla_any_finite (a : F.P) : Module.Finite K (d.nabla a) := by
  obtain ⟨rank,hr⟩ := CharTwo.root_structure K G red F d
  exact (rank.sectionData hr red).finite a

variable {d X}

include red in
theorem GoodFiltration.finite (J : d.GoodFiltration X) (n : ℕ) : Module.Finite K (J.stage n) := by
  induction n with
  | zero =>
    rw [J.zero]
    exact Module.Finite.bot _ _
  | succ n ih =>
    rcases (J.rational (G.separating_of_smooth red.smooth)).factor n with e|⟨a,_,p,hp,hk,_⟩
    · rw [←e]
      exact ih
    let := d.nabla_any_finite red a
    exact Module.Finite.of_exact (f := J.step n) (g := p) hk hp

end
end CharTwo.AffineGroup.Flag.Data
