import PhaseTwo.ACArcs

/-! # Coordinate-ring pullback by the canonical exponential -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem cone_ext {b c : G.Cone}
    (h : ∀ x : Null G, coneEval x.val x.property b = coneEval x.val x.property c) :
    b = c := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : IsReduced G.Cone := G.polyD.cone_reduced
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ (b-c)).mp
  intro f _
  rw [map_sub, ← CharTwo.Extension.Rigidity.coneEval_lieOfConePoint f]
  exact sub_eq_zero.mpr (h _)

theorem involution_ext {b c : G.Involutions} (red : G.Reductive)
    (h : ∀ x : Null G, involutionEval (expPoint red x).val (expPoint red x).property b =
      involutionEval (expPoint red x).val (expPoint red x).property c) : b = c := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let : IsReduced G.Involutions := Inversion.locus_reduced G.σ
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ (b-c)).mp
  intro f _
  have he := h (psiPoint red (G.involutionPoints f))
  rw [expPoint_psiPoint, involutionEval, Equiv.symm_apply_apply] at he
  exact (map_sub f b c).trans (sub_eq_zero.mpr he)

/-- The map on functions corresponds to the specified pointwise exponential. -/
def Pullback (red : G.Reductive) (φ : G.Involutions →ₐ[K] G.Cone) : Prop :=
  ∀ (x : Null G) (a : G.Involutions), coneEval x.val x.property (φ a) =
    involutionEval (expPoint red x).val (expPoint red x).property a

theorem exists_pullback (red : G.Reductive) (h : ∀ a : A, RegularCoefficients red a) :
    ∃ φ : G.Involutions →ₐ[K] G.Cone, Pullback red φ := by
  have hreg (a : G.Involutions) :
      ∃ b : G.Cone, ∀ x : Null G, coneEval x.val x.property b =
        involutionEval (expPoint red x).val (expPoint red x).property a := by
    obtain ⟨u,rfl⟩ := Inversion.restrict_surjective G.σ a
    exact regular_of_coefficients red (h u)
  choose f hf using hreg
  refine ⟨{ toFun := f
            map_one' := cone_ext fun x => by rw [hf, map_one, map_one]
            map_mul' := fun a b => cone_ext fun x => by rw [hf, map_mul, map_mul, hf, hf]
            map_zero' := cone_ext fun x => by rw [hf, map_zero, map_zero]
            map_add' := fun a b => cone_ext fun x => by rw [hf, map_add, map_add, hf, hf]
            commutes' := fun c => cone_ext fun x => by rw [hf, AlgHom.commutes, AlgHom.commutes] },
    fun x a => hf a x⟩

variable {red : G.Reductive} {φ : G.Involutions →ₐ[K] G.Cone}

theorem Pullback.injective (h : Pullback red φ) : Function.Injective φ := by
  intro a b hab
  exact involution_ext red fun x => by rw [← h, ← h, hab]

theorem Pullback.square (h : Pullback red φ) (b : G.Cone) :
    φ (frobPsiRingHom red b) = b^2 := by
  apply cone_ext
  intro x
  rw [h, frobPsiRingHom_eval, psiPoint_expPoint, map_pow]

theorem Pullback.equivariant (h : Pullback red φ) (g : G.Point K) (b : G.Involutions) :
    (G.coneAction red.smooth).act g (φ b) = φ ((G.involutionAction red.smooth).act g b) := by
  apply cone_ext
  intro x
  have hc := coneEval_translate red.smooth x.val x.property g⁻¹ (tr x g⁻¹).property rfl
  have hi := involutionEval_translate red.smooth (expPoint red x).property
    (expPoint red (tr x g⁻¹)).property g⁻¹ (expPoint_equivariant red g⁻¹ x).symm
  rw [inv_inv] at hc hi
  refine (DFunLike.congr_fun hc (φ b)).symm.trans ?_
  rw [h, hi, h, AlgHom.comp_apply]

theorem Pullback.iso (h : Pullback red φ) (hs : Function.Surjective φ) : ExpIsVarietyIso red := by
  let e := AlgEquiv.ofBijective φ ⟨h.injective,hs⟩
  exact ⟨e,rationalIso_of_points (G.separating_of_smooth red.smooth) h.equivariant,
    fun x => AlgHom.ext fun a => (h x a).symm⟩

def jet (G : AffineGroup K A) : A →ₗ[K] G.Cone :=
  G.polyD.restrict.toLinearMap.comp G.linearJet

omit [IsAlgClosed K] in
theorem jet_eval (x : Null G) (a : A) :
    coneEval x.val x.property (jet G a) = x.val.val.lin a := by
  change coneEval _ _ (G.polyD.restrict (G.linearJet a)) = _
  rw [coneEval_poly, G.linearJet_apply, Restricted.atVector_linear]
  rfl

omit [IsAlgClosed K] in
theorem jet_product (a b : A) :
    jet G (a*b) = G.ε a • jet G b + G.ε b • jet G a := by
  simp only [jet, LinearMap.comp_apply, G.linearJet_product, map_add, map_smul]

omit [IsAlgClosed K] in
/-- A subalgebra of the cone containing enough linear coordinates is the whole algebra. -/
theorem all_of_jet (S : Subalgebra K G.Cone)
    (h : ∀ v : G.lie, (∀ a : A, jet G a ∈ S → v.val.lin a = 0) → v = 0) (c : G.Cone) :
    c ∈ S := by
  have hj (a : A) : jet G a ∈ S := by
    by_contra hne
    obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := S.toSubmodule) hne inferInstance
    have hder : Dual.ofLin G (f.comp (jet G)) ∈ G.lie := by
      intro x y
      simp only [Dual.lin_ofLin, LinearMap.comp_apply, jet_product, map_add, map_smul,
        smul_eq_mul]
    have he := h ⟨_,hder⟩ fun x hx => by
      have hmem : f (jet G x) ∈ S.toSubmodule.map f := ⟨_,hx,rfl⟩
      rwa [hg,Submodule.mem_bot] at hmem
    exact hf (congrArg (fun v : G.lie => v.val.lin a) he)
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective c
  induction p using MvPolynomial.induction_on with
  | C u =>
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    exact S.algebraMap_mem _
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul, ← G.linearJet_coordLift i]
    exact S.mul_mem ha (hj _)

end
end CharTwo.PhaseTwo.AC
