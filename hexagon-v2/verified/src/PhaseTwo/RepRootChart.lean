import PhaseTwo.RepRootAnti
import PhaseTwo.RepLieMotion

/-!
# The reduced chart for a dominant root
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root

variable (e : RootEnds g h)

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    (hs : Function.Surjective π)
    (hp : ∀ b, π b = 0 ↔ Lattice.pair b (d.coroot a) = 0)
local notation "Sₐ" => subtorus F.T hs
local notation "Jₐ" => Torus.central (subtorus F.T hs) ⊤

open _root_.PhaseTwo.Residual
variable {Q : AffineGroup K B} (P : LieProjection (subtorus F.T hs) Q)

variable [Algebra.FiniteType K B] {n : ℕ}
    (b' : Basis (Fin n) K (e.params × orbitImage (p.vectors a)))
    {ψ : G.Cone →ₐ[K] coneProd Q n}

def RootChart (ψ : G.Cone →ₐ[K] coneProd Q n) : Prop :=
  ∃ m : LieMotion Fₐ, ∀ z : coneProd Q n →ₐ[K] K, (z.comp ψ).comp G.polyD.restrict =
    atVec G.lieBasis (lieAmbient (rootSlice g h ht red e) m
      (chartInput (rootBase g h ht red e hs hp P) (coneProdVec Q b' z)))

theorem root_chart (rank : d.RootRank) (hr : d.NoDouble) :
    ∃ ψ : G.Cone →ₐ[K] coneProd Q n, JetAt ψ (coneProdOrigin Q) ∧
      (coneProdOrigin Q).comp ψ = coneEval Fₐ (p.vectors_square g.root) ∧
      RootChart g h ht red e hs hp P b' ψ := by
  let := G.finite_lie
  obtain ⟨m⟩ := weight_motion rank hr (p.vectors_weight g.root) (p.vectors_square g.root)
  obtain ⟨ψ,hj,hv,he⟩ := lie_product_chart m (rootBase g h ht red e hs hp P) b'
  exact ⟨ψ,hj,hv,m,he⟩

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem coneProd_zero {U : Type} [AddCommGroup U] [Module K U]
    (b : Basis (Fin n) K U) (v : Q.lie) (hv : Q.rsq v = 0) :
    coneProdVec Q b (origin (coneEval v hv) n) = (v,0) := by
  open MvPolynomial in
  apply Prod.ext
  · apply Q.lieBasis.equivFun.injective
    funext i
    change Q.lieBasis.coord i (coneProdVec Q b (origin (coneEval v hv) n)).1 =
      Q.lieBasis.coord i v
    rw [coneProd_fst]
    change coneEval v hv (MvPolynomial.aeval (R := Q.Cone) (0 : Fin n → Q.Cone)
      (MvPolynomial.C _)) = _
    rw [MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact atVec_X Q.lieBasis v i
  apply b.equivFun.injective
  funext i
  change b.coord i (coneProdVec Q b (origin (coneEval v hv) n)).2 = b.coord i 0
  rw [coneProd_snd,map_zero]
  change coneEval v hv (MvPolynomial.aeval (R := Q.Cone) (0 : Fin n → Q.Cone)
    (MvPolynomial.X i)) = 0
  rw [MvPolynomial.aeval_X]
  exact map_zero _

theorem RootChart.axis (hc : RootChart g h ht red e hs hp P b' ψ)
    (v : rootVariable (αr)) (hv : Q.rsq (P.map v.val) = 0) :
    ((origin (coneEval (P.map v.val) hv) n).comp ψ).comp G.polyD.restrict =
      atVec G.lieBasis (correctedRoot g h 1 0 v.val) := by
  obtain ⟨m,he⟩ := hc
  rw [he,coneProd_zero]
  let L := rootBase g h ht red e hs hp P
  change atVec G.lieBasis
    (m.move 0 (rootLift g h e (baseRet L (L.incl (v,0))) + adSection (p.vectors_square g.root) 0)) = _
  rw [baseRet_incl,map_zero,add_zero,m.init]
  change atVec G.lieBasis (correctedRoot g h (1 + e.bot 0) (e.top 0) v.val) = _
  rw [map_zero,map_zero,add_zero]

theorem RootChart.orbit (hc : RootChart g h ht red e hs hp P b' ψ)
    (z : coneProd Q n →ₐ[K] K) :
    ∃ (v : rootVariable (αr)) (t : e.params) (c : K) (l : G.Point K),
      P.map v.val = (coneProdVec Q b' z).1 ∧
      (z.comp ψ).comp G.polyD.restrict =
        atVec G.lieBasis (c • localAd l (rootLift g h e (v,t))) := by
  obtain ⟨m,he⟩ := hc
  let L := rootBase g h ht red e hs hp P
  let y := coneProdVec Q b' z
  let w := baseRet L (y.1,y.2.1)
  obtain ⟨l,hl⟩ := m.orbit y.2.2
  refine ⟨w.1,w.2,m.scale y.2.2,l,?_,?_⟩
  · exact congrArg Prod.fst (baseIncl_ret L (y.1,y.2.1) (coneProd_sq Q b' z))
  rw [he]
  change atVec G.lieBasis (m.move y.2.2 (rootLift g h e w + adSection (p.vectors_square g.root) 0)) = _
  rw [map_zero,add_zero,hl]


theorem corrected_fixed (hu : G.rsq u = 0) (hv : Sh u = u)
    (he : G.model.ad Eₐ u = 0) :
    correctedRoot g h 1 0 u = Fₐ + u := by
  have hk : rootCoeff g h 0 u = 0 := by
    rw [rootCoeff,rootError,hv,hu,map_zero,map_zero,sub_self,map_zero,add_zero]
  have hd : rootDenom g h 1 u = 1 := by
    rw [rootDenom,low_middle,one_smul,hv,he,add_zero,Root.coroot_square,sub_self,map_zero,add_zero]
  simp only [correctedRoot,hd,hk,one_pow,one_smul,mul_zero,zero_smul,add_zero,lowBlock,hv]

theorem RootChart.fixed (hc : RootChart g h ht red e hs hp P b' ψ)
    (v : rootVariable (αr)) (hv : Q.rsq (P.map v.val) = 0) (hu : G.rsq v.val = 0)
    (hw : Sh v.val = v.val) (he : G.model.ad Eₐ v.val = 0)
    (hy : G.rsq (Fₐ + v.val) = 0) :
    (origin (coneEval (P.map v.val) hv) n).comp ψ = coneEval (Fₐ + v.val) hy := by
  apply AlgHom.ext
  intro x
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective x
  have ha := hc.axis g h ht red e hs hp P b' v hv
  rw [corrected_fixed g h hu hw he] at ha
  exact DFunLike.congr_fun ha p

end PhaseTwo.Rep
