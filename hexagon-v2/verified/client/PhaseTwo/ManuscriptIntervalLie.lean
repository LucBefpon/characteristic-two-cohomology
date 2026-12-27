import PhaseTwo.ManuscriptIntervalJoin
import CharTwo.SymbolPairTranslation

/-! # Corollary 9.4. A simultaneous square on the cone and a Lie orbit closure -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open _root_.PhaseTwo.Rep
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


def LieSquare (x : Null G) (z : Null Q) (v : Coord x.property →ₐ[K] K)
    (u : Coord z.property →ₐ[K] K) (n : ℕ) : Prop :=
  PolynomialSquare (quotient x.property) (quotient z.property) v u n

theorem unmove (red : G.Reductive) (redQ : Q.Reductive) (r : G.Point K) (l : Q.Point K)
    (h : LieSquare x z (v.comp (closedAct red.smooth x r).toAlgHom)
      (u.comp (closedAct redQ.smooth z l).toAlgHom) n) : LieSquare x z v u n := by
  have h₁ : Square (quotient x.property) (quotient x.property) v
      (v.comp (closedAct red.smooth x r).toAlgHom) :=
    .inverse (Isomorphism.actEquiv (G.coneAction red.smooth) r⁻¹) (closedAct red.smooth x r)
      (AlgHom.ext fun a => (Equivariant.on_act (closure_equivariant red.smooth x.property)
        r⁻¹ a)) rfl
  have h₂ : Square (quotient z.property) (quotient z.property)
      (u.comp (closedAct redQ.smooth z l).toAlgHom) u :=
    .equiv (Isomorphism.actEquiv (Q.coneAction redQ.smooth) l⁻¹) (closedAct redQ.smooth z l)
      (AlgHom.ext fun a => (Equivariant.on_act (closure_equivariant redQ.smooth z.property)
        l⁻¹ a)) rfl
  exact (h₁.trans h).trans (h₂.affine n)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem inside_aux [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    [IsDomain R] [IsDomain B] {f : A →ₐ[K] S} {p : A →ₐ[K] R} {q : S →ₐ[K] B}
    {w : B →ₐ[K] K} {y : R →ₐ[K] K} (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : Branch.Detects R) (hd : ringKrullDim R ≤ ringKrullDim B)
    (hc : RingHom.ker p ≤ RingHom.ker (q.comp f))
    (hj : JetAt f (w.comp q)) (he : (w.comp q).comp f = y.comp p) : Square p q y w := by
  let := Algebra.FiniteType.of_surjective _ hq
  let g := AlgHom.liftOfSurjective p hp (q.comp f) hc
  have hg : g.comp p = q.comp f := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨f,g,hg,hj,Branch.jet_restrict hj hg.symm hp hq hd hr,?_⟩
  apply AlgHom.ext
  intro t
  obtain ⟨a,rfl⟩ := hp t
  exact DFunLike.congr_fun (show (w.comp g).comp p = y.comp p by
    rw [AlgHom.comp_assoc,hg,← AlgHom.comp_assoc,he]) a

variable {ψ : G.Cone →ₐ[K] coneProd Q n}

theorem inside (red : G.Reductive) (redQ : Q.Reductive)
    (hc : ChartInside x z ψ)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin n) (Coord z.property)))
    (hj : JetAt ψ (origin (u.comp (quotient z.property)) n))
    (he : (origin (u.comp (quotient z.property)) n).comp ψ = v.comp (quotient x.property)) :
    LieSquare x z v u n := by
  let := coord_domain red x
  let := coord_domain redQ z
  let := lie_finite red x
  let := lie_finite redQ z
  let : Algebra.FiniteType K Q.Cone :=
    Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  let := Chart.poly_type K (Fin n) Q.Cone
  let := Chart.poly_type K (Fin n) (Coord z.property)
  let q := mapAlgHom (σ := Fin n) (quotient z.property)
  have hp := quotient_surjective x.property
  have hq : Function.Surjective q :=
    map_surjective (quotient z.property).toRingHom (quotient_surjective z.property)
  rw [← origin_map] at hj he
  exact inside_aux (f := ψ) hp hq (Branch.lie_detects red x) hd hc hj he

theorem translated (red : G.Reductive) (redQ : Q.Reductive)
    (hc : ChartInside x z ψ)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin n) (Coord z.property)))
    {a b : Q.lie} {c d : G.lie}
    (ha : Q.rsq a = 0) (hb : Q.rsq b = 0) (hc' : G.rsq c = 0) (hd' : G.rsq d = 0)
    (hu : u.comp (lieRestrict z) = Q.model.atVector a)
    (hv : v.comp (lieRestrict x) = G.model.atVector c)
    (l : Q.Point K) (r : G.Point K) (hl : localAd l a = b) (hr : localAd r c = d)
    (hj : JetAt ψ (origin (coneEval b hb) n))
    (he : (origin (coneEval b hb) n).comp ψ = coneEval d hd') :
    LieSquare x z v u n := by
  have hl' := closedAct_mark redQ.smooth l ha hb hu hl
  have hr' := closedAct_mark red.smooth r hc' hd' hv hr
  rw [← hl'] at hj he
  rw [← hr'] at he
  exact unmove red redQ r l (inside red redQ hc hd hj he)

end
end PhaseTwo.ManuscriptInterval
