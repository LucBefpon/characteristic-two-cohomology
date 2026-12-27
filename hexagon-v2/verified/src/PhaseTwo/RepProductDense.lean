import PhaseTwo.RepProductRestrict

/-!
# Testing containment on the dense Borel orbit
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup CharTwo.Local CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration _root_.PhaseTwo.Orbit _root_.PhaseTwo.Span
open CharTwo.AffineGroup.AlgebraAction
variable {Q : AffineGroup K B} [Algebra.FiniteType K B]
    {n : ℕ} {x : Null G} {z : Null Q}
    {u : Coord z.property →ₐ[K] K} {v : Coord x.property →ₐ[K] K}
open MvPolynomial

omit [CharP K 2] in
theorem product_test {I : Type} [Finite I] {p : R →ₐ[K] S} {U : Set (R →ₐ[K] K)}
    (h : ∀ a : R, (∀ t ∈ U, t a = 0) → p a = 0) (b : MvPolynomial I R)
    (hb : ∀ c : MvPolynomial I R →ₐ[K] K,
      c.comp (IsScalarTower.toAlgHom K R _) ∈ U → c b = 0) : mapAlgHom p b = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [mapAlgHom_apply,coeff_map]
  apply h
  intro t ht
  have hz : (mapAlgHom (σ := I) t) b = 0 := by
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro c _
    apply hb (c.comp (mapAlgHom t))
    have he : (c.comp (mapAlgHom (σ := I) t)).comp (IsScalarTower.toAlgHom K R _) = t := by
      apply AlgHom.ext
      intro r
      change c (mapAlgHom t (C r)) = _
      rw [mapAlgHom_apply,map_C]
      exact (c.commutes _).trans (Algebra.algebraMap_self_apply _)
    rwa [he]
  have he := congrArg (fun f : MvPolynomial I K => f.coeff d) hz
  rw [mapAlgHom_apply,coeff_map] at he
  exact he

variable {W : Q.Flag}
def BorelMarks (W : Q.Flag) (z : Null Q) : Set (Q.Cone →ₐ[K] K) :=
  {y | ∃ l ∈ W.U, ∃ t ∈ W.T.τ.range, y = coneEval (tr z (l⁻¹*t⁻¹)).val (tr z (l⁻¹*t⁻¹)).property}

omit [IsAlgClosed K] in
theorem borel_test (s : Q.Smooth) (hd : BorelDenseAt s W z.property)
    (b : Q.Cone) (hb : ∀ t ∈ BorelMarks W z, t b = 0) : quotient z.property b = 0 := by
  apply (quotient_orbit_iff s _ _).mpr
  apply hd
  intro l hl t ht
  rw [orbitAt_eval,← AlgHom.comp_apply,← coneEval_translate s _ z.property _
    (tr z (l⁻¹*t⁻¹)).property rfl]
  exact hb _ ⟨l,hl,t,ht,rfl⟩

theorem chart_inside_of_borel (s : Q.Smooth) (hd : BorelDenseAt s W z.property)
    {ψ : G.Cone →ₐ[K] coneProd Q n}
    (hc : ∀ c : coneProd Q n →ₐ[K] K, c.comp (IsScalarTower.toAlgHom K Q.Cone _) ∈ BorelMarks W z →
      ∃ v ∈ _root_.PhaseTwo.Span.closure x, (c.comp ψ).comp G.polyD.restrict = G.model.atVector v) :
    ChartInside x z ψ := by
  intro b hb
  apply product_test (borel_test s hd)
  intro c hc'
  obtain ⟨v,hv,he⟩ := hc c hc'
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  change ((c.comp ψ).comp G.polyD.restrict) p = 0
  rw [he]
  exact hv p hb


end PhaseTwo.Rep
