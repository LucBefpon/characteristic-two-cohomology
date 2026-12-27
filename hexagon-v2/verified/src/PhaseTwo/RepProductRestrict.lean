import PhaseTwo.RepProductMove

/-!
# Restricting a cone chart to a pair of orbit closures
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

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem restrict_product [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    [IsDomain R] [IsDomain B] {f : A →ₐ[K] S} {p : A →ₐ[K] R} {q : S →ₐ[K] B}
    {w : B →ₐ[K] K} {y : R →ₐ[K] K} (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : Branch.Detects R) (hd : ringKrullDim R ≤ ringKrullDim B)
    (hc : RingHom.ker p ≤ RingHom.ker (q.comp f))
    (hj : JetAt f (w.comp q)) (he : (w.comp q).comp f = y.comp p) :
    ∃ φ : R →ₐ[K] B, JetAt φ w ∧ w.comp φ = y := by
  let := Algebra.FiniteType.of_surjective _ hq
  let φ := AlgHom.liftOfSurjective p hp (q.comp f) hc
  have hφ : φ.comp p = q.comp f := AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨φ,Branch.jet_restrict hj hφ.symm hp hq hd hr,?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨b,rfl⟩ := hp a
  change (w.comp (φ.comp p)) b = (y.comp p) b
  rw [hφ,← AlgHom.comp_assoc,he]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem restrict_polynomial [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    [IsDomain R] [IsDomain B] {f : A →ₐ[K] MvPolynomial (Fin n) S}
    {p : A →ₐ[K] R} {q : S →ₐ[K] B} {w : B →ₐ[K] K} {y : R →ₐ[K] K}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : Branch.Detects R) (hd : ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin n) B))
    (hc : RingHom.ker p ≤ RingHom.ker ((mapAlgHom q).comp f))
    (hj : JetAt f (origin (w.comp q) n)) (he : (origin (w.comp q) n).comp f = y.comp p) :
    ∃ φ : R →ₐ[K] MvPolynomial (Fin n) B, JetAt φ (origin w n) ∧ (origin w n).comp φ = y := by
  let : Algebra.FiniteType K (MvPolynomial (Fin n) S) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K S) inferInstance
  have hq' : Function.Surjective (mapAlgHom (σ := Fin n) q) := map_surjective q.toRingHom hq
  rw [← origin_map] at hj he
  exact restrict_product (q := mapAlgHom q) (f := f) hp hq' hr hd hc hj he

def ChartInside (x : Null G) (z : Null Q) (ψ : G.Cone →ₐ[K] coneProd Q n) : Prop :=
  RingHom.ker (quotient x.property) ≤
    RingHom.ker ((mapAlgHom (quotient z.property)).comp ψ)

variable {ψ : G.Cone →ₐ[K] coneProd Q n}

theorem ChartInside.restrict (red : G.Reductive) (redQ : Q.Reductive)
    (hc : ChartInside x z ψ)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin n) (Coord z.property)))
    (hj : JetAt ψ (origin (u.comp (quotient z.property)) n))
    (he : (origin (u.comp (quotient z.property)) n).comp ψ = v.comp (quotient x.property)) :
    ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin n) (Coord z.property),
      JetAt φ (origin u n) ∧ (origin u n).comp φ = v := by
  let := coord_domain red x
  let := coord_domain redQ z
  let : Algebra.FiniteType K (Coord x.property) :=
    Algebra.FiniteType.of_surjective _ (lie_surj x)
  let : Algebra.FiniteType K Q.Cone :=
    Algebra.FiniteType.of_surjective _ Q.polyD.restrict_surjective
  exact restrict_polynomial (f := ψ) (quotient_surjective x.property)
    (quotient_surjective z.property) (Branch.lie_detects red x) hd hc hj he

theorem ChartInside.translated (red : G.Reductive) (redQ : Q.Reductive)
    (hc : ChartInside x z ψ)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin n) (Coord z.property)))
    {a b : Q.lie} {c d : G.lie}
    (ha : Q.rsq a = 0) (hb : Q.rsq b = 0) (hc' : G.rsq c = 0) (hd' : G.rsq d = 0)
    (hu : u.comp (lieRestrict z) = Q.model.atVector a)
    (hv : v.comp (lieRestrict x) = G.model.atVector c)
    (l : Q.Point K) (r : G.Point K) (hl : localAd l a = b) (hr : localAd r c = d)
    (hj : JetAt ψ (origin (coneEval b hb) n))
    (he : (origin (coneEval b hb) n).comp ψ = coneEval d hd') :
    ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin n) (Coord z.property),
      JetAt φ (origin u n) ∧ (origin u n).comp φ = v := by
  have hl' := closedAct_mark redQ.smooth l ha hb hu hl
  have hr' := closedAct_mark red.smooth r hc' hd' hv hr
  rw [← hl'] at hj he
  rw [← hr'] at he
  obtain ⟨φ,hφ,hφ'⟩ := hc.restrict red redQ hd hj he
  exact unmove_chart _ _ hφ hφ'


end PhaseTwo.Rep
