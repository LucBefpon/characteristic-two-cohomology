import PhaseTwo.ManuscriptLateSmallOrthogonal

/-! # Corollary 12.4, special orthogonal representations on test rings -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}

structure Family (G : AffineGroup K A) (n : ℕ) (alt : Bool) where
  ρ : ∀ (R : Type) [CommRing R] [Algebra K R] [CharP R 2], G.Point R →* SO.End n alt R
  natural : ∀ {R S : Type} [CommRing R] [Algebra K R] [CharP R 2]
    [CommRing S] [Algebra K S] [CharP S 2] (g : G.Point R) (φ : R →ₐ[K] S),
    (ρ R g).map φ = ρ S (Point.extend φ g)
  domain : ∀ {R : Type} [CommRing R] [Algebra K R] [CharP R 2] [IsDomain R]
    (g : G.Point R), SO.Preserves (ρ R g)

namespace Family
variable (F : Family G n alt) [CharP K 2] [Algebra.FiniteType K A]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem unit [Algebra K R] [CharP R 2] (g : G.Point R) : IsUnit (F.ρ R g) :=
  (Group.isUnit g).map (F.ρ R)

theorem special (red : G.Reductive) (g : G.Point K) : SO.Special (F.ρ K g) := by
  let := red.domain
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let u : G.Point A := ⟨AlgHom.id K A⟩
  refine SO.connected ⟨F.domain g,F.unit g⟩ (F.ρ A u) ⟨F.domain u,F.unit u⟩
    g.eval (1 : G.Point K).eval (F.natural _ _) ?_
  rw [F.natural]
  exact map_one (F.ρ K)

theorem orthogonal (red : G.Reductive) [Algebra K R] [CharP R 2] (g : G.Point R) :
    SO.Orthogonal (F.ρ R g) := by
  let := red.domain
  let := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let u : G.Point A := ⟨AlgHom.id K A⟩
  refine ⟨⟨?_,?_⟩,F.unit g⟩
  · have hg : (F.ρ A u).map g.eval = F.ρ R g := F.natural u g.eval
    intro i j
    rw [← hg,Matrix.map_apply,(F.domain u).fixed,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  intro x
  let B := MvPolynomial (Index n alt) A
  let v : G.Point B := Point.extend (IsScalarTower.toAlgHom K A B) u
  let q : B →ₐ[K] R :=
    { MvPolynomial.eval₂Hom g.eval.toRingHom x with
      commutes' := fun c => by
        change MvPolynomial.eval₂Hom g.eval.toRingHom x
          (MvPolynomial.C (algebraMap K A c)) = _
        simp }
  have he : Point.extend q v = g := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change q (MvPolynomial.C a) = g.eval a
    change MvPolynomial.eval₂Hom g.eval.toRingHom x (MvPolynomial.C a) = _
    simp
  have h := congrArg q.toRingHom ((F.domain v).norm MvPolynomial.X)
  have hx : q ∘ MvPolynomial.X = x := by
    funext i
    change MvPolynomial.eval₂Hom g.eval.toRingHom x (MvPolynomial.X i) = _
    simp
  rw [SO.form_map,SO.form_map] at h
  simp only [RingHom.map_mulVec,← Function.comp_def,hx,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    F.natural,he] at h
  exact h
end Family

end
end PhaseTwo.ManuscriptLate.Small
