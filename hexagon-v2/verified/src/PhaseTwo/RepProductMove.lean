import PhaseTwo.RepJetAxis
import PhaseTwo.SpanLieLine
import PhaseTwo.BranchOrbit
import PhaseTwo.MultiplicityLocalProduct

/-!
# Moving the two marked points of an orbit-closure chart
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

omit [CharP K 2] [IsAlgClosed K] in
theorem origin_map (e : S →ₐ[K] R) (a : R →ₐ[K] K) (n : ℕ) :
    (origin a n).comp (mapAlgHom e) = origin (a.comp e) n := by
  apply algHom_ext'
  · apply AlgHom.ext
    intro s
    change origin a n (mapAlgHom e (C s)) = origin (a.comp e) n (C s)
    rw [mapAlgHom_apply,map_C,origin_C,origin_C]
    rfl
  intro i
  rw [AlgHom.comp_apply,mapAlgHom_apply,map_X,origin_X,origin_X]

omit [CharP K 2] [IsAlgClosed K] in
theorem unmove_chart {w : R →ₐ[K] K} {y : S →ₐ[K] K} (e : R ≃ₐ[K] R) (l : S ≃ₐ[K] S)
    {φ : R →ₐ[K] MvPolynomial (Fin n) S}
    (hj : JetAt φ (origin (y.comp l.toAlgHom) n))
    (he : (origin (y.comp l.toAlgHom) n).comp φ = w.comp e.toAlgHom) :
    ∃ ψ : R →ₐ[K] MvPolynomial (Fin n) S,
      JetAt ψ (origin y n) ∧ (origin y n).comp ψ = w := by
  let p := mapAlgEquiv (Fin n) l
  have hp : (origin y n).comp p.toAlgHom = origin (y.comp l.toAlgHom) n :=
    origin_map l.toAlgHom y n
  refine ⟨p.toAlgHom.comp (φ.comp e.symm.toAlgHom),?_,?_⟩
  · apply (JetAt.of_equiv p _).comp
    rw [hp]
    exact hj.comp (JetAt.of_equiv _ _)
  rw [← AlgHom.comp_assoc,hp,← AlgHom.comp_assoc,he]
  exact AlgHom.ext fun r => congrArg w (e.apply_symm_apply r)

def closedAct (s : G.Smooth) (x : Null G) (l : G.Point K) : Coord x.property ≃ₐ[K] Coord x.property :=
  let Y := closureAction s x.property
  AlgEquiv.ofAlgHom (Y.act l⁻¹) (Y.act l)
    (by rw [← Y.act_mul,inv_mul_cancel,Y.act_one])
    (by rw [← Y.act_mul,mul_inv_cancel,Y.act_one])

theorem closedAct_mark (s : G.Smooth) (l : G.Point K)
    {a b : G.lie} (ha : G.rsq a = 0) (hb : G.rsq b = 0)
    (hv : v.comp (lieRestrict x) = G.model.atVector a) (hl : localAd l a = b) :
    (v.comp (closedAct s x l).toAlgHom).comp (quotient x.property) = coneEval b hb := by
  have hv' : v.comp (quotient x.property) = coneEval a ha := by
    apply AlgHom.ext
    intro y
    obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective y
    exact DFunLike.congr_fun hv p
  rw [coneEval_translate s _ ha l hb hl,← hv']
  apply AlgHom.ext
  intro f
  exact congrArg v (Equivariant.on_act (closure_equivariant s x.property) l⁻¹ f)


end PhaseTwo.Rep
