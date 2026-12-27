import PhaseTwo.OrbitGraded
import PhaseTwo.OrbitOrder

/-!
# The splitting and the induced order on a paired orbit closure

The maps into the actual tangent ring are kept throughout. In particular
the graded isomorphism on the invariant subalgebra is compatible with
the quotient of the full tangent ring.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.Symbol
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.TangentAndRees CharTwo.ExtensionA204.FaceAndDoubleRees
open CharTwo.Extension.ConstantRees CharTwo.Extension.IntrinsicOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

abbrev LieImage (red : G.Reductive) (x : Null G) :=
  AZ₀ red (splitting red) (groupIdeal red x)

abbrev GroupImage (red : G.Reductive) (x : Null G) := AZ (groupIdeal red x)

abbrev tangent (red : G.Reductive) (x : Null G) := Gr (adic (nZ (groupIdeal red x)))

abbrev atOne (G : AffineGroup K A) := Gr (adic (Highest.involutionMaximal G))

def tangentQuot (red : G.Reductive) (x : Null G) : atOne G →ₐ[K] tangent red x :=
  gradedQuot (groupRes red x) (Highest.involutionMaximal G)

theorem tangentQuot_surjective (red : G.Reductive) (x : Null G) :
    Function.Surjective (tangentQuot red x) :=
  gradedQuot_surj _ (group_model red x).onto

def paired (red : G.Reductive) (x : Null G) : LieImage red x ≃ₐ[K] GroupImage red x :=
  phiZ red (splitting red) (groupIdeal_prime red x).isRadical

def onLie (red : G.Reductive) (x : Null G) : G.FirstExt →ₐ[K] LieImage red x :=
  toAZ₀ red (splitting red) (groupIdeal red x)

theorem paired_onLie (red : G.Reductive) (x : Null G) (v : G.FirstExt) :
    paired red x (onLie red x v) = toAZ (groupIdeal red x) (splitting red v) :=
  phiZ_toAZ₀ red (splitting red) (groupIdeal_prime red x).isRadical v

theorem onLie_zero (red : G.Reductive) (x : Null G) (v : G.FirstExt) :
    onLie red x v = 0 ↔ quotient x.property (evalExt red v) = 0 := by
  rw [← Subtype.val_inj,quotient_zero]
  change Ideal.Quotient.mk (psiIdeal red (splitting red) (groupIdeal red x))
    (evalExt red v) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,psiIdeal_eq]
  rfl

def grading (red : G.Reductive) (x : Null G) : NatGrading K (LieImage red x) :=
  AZ₀NatGrading red (splitting red) (groupIdeal_prime red x).isRadical
    (homogeneous_of_dilationStable G red (stable red x))

theorem grading_proj (red : G.Reductive) (x : Null G) (v : G.FirstExt) (q : ℕ) :
    (grading red x).proj q (onLie red x v) =
      onLie red x ((firstExtNatGrading G).proj q v) := by
  let I := groupIdeal red x
  let φ := splitting red
  let e := AZ₀EquivQuot red φ (groupIdeal_prime red x).isRadical
  let J := (I.comap G.evalT.toRingHom).comap φ.toRingHom
  have h : ∀ a ∈ J, ∀ k, (firstExtNatGrading G).proj k a ∈ J := by
    intro a ha k
    have hJ : (psiIdeal red φ I).comap (evalExt red).toRingHom = J :=
      psiIdeal_comap_evalExt red φ (groupIdeal_prime red x).isRadical
    rw [← hJ] at ha ⊢
    exact homogeneous_of_dilationStable G red (stable red x) a ha k
  have he : e.symm (onLie red x v) = Ideal.Quotient.mk J v := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change e (((firstExtNatGrading G).quotient J h).proj q (e.symm (onLie red x v))) = _
  rw [he]
  rfl

theorem order_induced (red : G.Reductive) (x : Null G) (q : ℕ) (z : GroupImage red x) :
    z ∈ FZ (groupIdeal red x) q ↔ z.val ∈ (nZ (groupIdeal red x))^q :=
  FZ_eq_inter_nZ_pow_of_dilationStable red (splitting_spec red)
    (groupIdeal_prime red x).isRadical (stable red x) q z

theorem sub_induced (red : G.Reductive) (x : Null G) :
    subFilt (nZ (groupIdeal red x)) (GroupImage red x) =
      (grading red x).inducedFilt (paired red x) := by
  funext q
  refine Eq.trans ?_ (FZ_eq_inducedFilt red (splitting_spec red)
    (groupIdeal_prime red x).isRadical (homogeneous_of_dilationStable G red (stable red x)) q)
  ext a
  exact (order_induced red x q a).symm

def symbols (red : G.Reductive) (x : Null G) :
    Gr (subFilt (nZ (groupIdeal red x)) (GroupImage red x)) ≃ₐ[K] LieImage red x :=
  (changeGr K (sub_induced red x)).trans ((grading red x).grEquiv (paired red x))

theorem symbols_term (red : G.Reductive) (x : Null G) (q : ℕ) (v : G.FirstExt)
    (hv : v ∈ G.FirstExtq q)
    (h : paired red x (onLie red x v) ∈
      subFilt (nZ (groupIdeal red x)) (GroupImage red x) q) :
    symbols red x (term _ q _ h) = onLie red x v := by
  rw [symbols,AlgEquiv.trans_apply,changeGr_term,NatGrading.grEquiv_term,
    AlgEquiv.symm_apply_apply,grading_proj,proj_of_degree hv]

def embed (red : G.Reductive) (x : Null G) : LieImage red x →ₐ[K] tangent red x :=
  (grIncl _ _).comp (symbols red x).symm.toAlgHom

theorem embed_inj (red : G.Reductive) (x : Null G) : Function.Injective (embed red x) :=
  (grIncl_injective _ _).comp (symbols red x).symm.injective

def ambient (red : G.Reductive) : G.FirstExt →ₐ[K] atOne G :=
  (grIncl _ _).comp (grSubFiltEquivExt red).symm.toAlgHom

theorem ambient_eval (red : G.Reductive) (v : G.FirstExt) :
    grAdicToCone red (ambient red v) = evalExt red v := by
  rw [ambient,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,grAdicToCone_comp_grIncl,
    AlgEquiv.apply_symm_apply]

omit [IsAlgClosed K] in
theorem ambient_square (red : G.Reductive) (z : atOne G) :
    ∃ v, ambient red v = z^2 := by
  let U := (G.involutionAction red.smooth).firstInvariants
  obtain ⟨y,hy⟩ := grIncl_squares (Highest.involutionMaximal G) U
    (fun a => (G.involutionAction red.smooth).squares_le (sq_mem K a)) z
  refine ⟨grSubFiltEquivExt red y,?_⟩
  rw [ambient,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply]
  exact hy

omit [IsAlgClosed K] in
theorem ambient_term (red : G.Reductive) {q : ℕ} {v : G.FirstExt} (hv : v ∈ G.FirstExtq q) :
    ambient red v = term (adic (Highest.involutionMaximal G)) q (G.evalT (splitting red v))
      ((mem_F_iff_evalT_mem_involutionMaximal_pow red _ _).mp
        ((splitting_spec red).mem_F hv)) := by
  have hf := (splitting_spec red).mem_F hv
  have hs : red.extSymbol (term G.F q (splitting red v) hf) = v := by
    rw [← G.orderSumEquiv_nat]
    exact (splitting_spec red).symbol_apply hv
  have e : (grSubFiltEquivExt red).symm v =
      (grSubFiltEquivGrF red).symm (term G.F q (splitting red v) hf) := by
    apply (grSubFiltEquivExt red).injective
    rw [AlgEquiv.apply_symm_apply,grSubFiltEquivExt,AlgEquiv.trans_apply,
      AlgEquiv.apply_symm_apply,hs]
  rw [ambient,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,e,grSubFiltEquivGrF_symm_term,grIncl_term]
  exact term_congr _ (evalT_eq_tateEvaluation red _).symm

theorem tangentQuot_term (red : G.Reductive) (x : Null G) {q : ℕ} {a : G.Involutions}
    (ha : a ∈ adic (Highest.involutionMaximal G) q) :
    tangentQuot red x (term (adic (Highest.involutionMaximal G)) q a ha) =
      term (adic (nZ (groupIdeal red x))) q (groupRes red x a) (by
        change groupRes red x a ∈ (Ideal.map (groupRes red x).toRingHom
          (Highest.involutionMaximal G))^q
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ ha) :=
  gradedQuot_term (groupRes red x) _ ha

theorem tangent_commutes (red : G.Reductive) (x : Null G) (v : G.FirstExt) :
    tangentQuot red x (ambient red v) = embed red x (onLie red x v) := by
  induction v using homogeneous_test with
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hpure q v hv =>
    have ht : toAZ (groupIdeal red x) (splitting red v) ∈ FZ (groupIdeal red x) q :=
      (mem_FZ_iff _ _ _).mpr (Submodule.mem_sup_left ((splitting_spec red).mem_F hv))
    have h : paired red x (onLie red x v) ∈
        subFilt (nZ (groupIdeal red x)) (GroupImage red x) q := by
      rw [paired_onLie]
      exact (order_induced red x q _).mp ht
    have e := (symbols red x).symm_apply_eq.mpr (symbols_term red x q v hv h).symm
    rw [ambient_term red hv,tangentQuot_term,embed,AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom,e,grIncl_term]
    apply term_congr
    rw [paired_onLie]
    rfl

end
end PhaseTwo.Orbit
