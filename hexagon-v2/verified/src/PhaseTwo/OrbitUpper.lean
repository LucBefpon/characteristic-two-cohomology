import PhaseTwo.OrbitRows

/-!
# The semigroup algebra of highest vectors on a face

Use the multiplicative normalization in the ambient ring. Torus projection
reads each coefficient after restriction since its designated highest
vector survives.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open AddMonoidAlgebra
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

structure Upper (d : F.Data) (J : Finset F.P) (Y : G.AlgebraAction C) where
  equiv : Y.upperFixed F ≃ₐ[K] AddMonoidAlgebra K (face d J)
  weight : ∀ a (x : Y.upperFixed F),
    x.val ∈ d.weight Y.rep a ↔ ∀ i : face d J, i.val ≠ a → (equiv x).coeff i = 0

def upperMap (u : d.UpperIso X) (J : Finset F.P) (he : PointEquivariant X Y f) :
    AddMonoidAlgebra K (face d J) →ₐ[K] Y.upperFixed F :=
  let res : X.upperFixed F →ₐ[K] Y.upperFixed F :=
    (f.comp (X.upperFixed F).val).codRestrict _ (fun x => he.map_upperFixed x.property)
  res.comp (u.equiv.symm.toAlgHom.comp (mapDomainAlgHom K K (faceToΛ d J)))

theorem upperMap_single (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (i : face d J) (c : K) :
    (upperMap u J he (single i c)).val = c • f (highestVec u (faceToΛ d J i)).val := by
  have hm : mapDomainAlgHom K K (faceToΛ d J) (single i c) =
      c • single (faceToΛ d J i) (1 : K) := by
    rw [smul_single,smul_eq_mul,mul_one]
    apply AddMonoidAlgebra.ext
    change Finsupp.mapDomain (faceToΛ d J) (Finsupp.single i c) = _
    rw [Finsupp.mapDomain_single,coeff_single]
  change f (u.equiv.symm (mapDomainAlgHom K K (faceToΛ d J) (single i c))).val = _
  rw [hm,map_smul,Subalgebra.coe_smul,map_smul]
  rfl

theorem upperMap_projection (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (i : face d J) (p : AddMonoidAlgebra K (face d J)) :
    (d.split Y.rep).proj i.val (upperMap u J he p).val =
      p.coeff i • f (highestVec u (faceToΛ d J i)).val := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,Subalgebra.coe_zero,map_zero,coeff_zero,Finsupp.zero_apply,zero_smul]
  | add p q hp hq =>
    rw [map_add,Subalgebra.coe_add,map_add,hp,hq,coeff_add,Finsupp.add_apply,add_smul]
  | single j c =>
    rw [upperMap_single,map_smul,coeff_single]
    have hw : f (highestVec u (faceToΛ d J j)).val ∈ d.weight Y.rep j.val :=
      he.map_weight (highestVec_weight u (faceToΛ d J j))
    by_cases h : i = j
    · subst j
      rw [(d.split Y.rep).proj_same hw,Finsupp.single_eq_same]
    rw [(d.split Y.rep).proj_other (fun e => h (Subtype.ext e)) hw,
      Finsupp.single_eq_of_ne h,smul_zero,zero_smul]

theorem upperMap_detect (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (i : face d J) (p : AddMonoidAlgebra K (face d J))
    (h : (d.split Y.rep).proj i.val (upperMap u J he p).val = 0) :
    p.coeff i = 0 := by
  have hn : f (highestVec u (faceToΛ d J i)).val ≠ 0 := (hf _).mpr i.property
  rw [upperMap_projection] at h
  exact (smul_eq_zero.mp h).resolve_right hn

theorem upperMap_inj (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J) :
    Function.Injective (upperMap u J he) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => upperMap_detect u he hf i p ?_)
  rw [hp,Subalgebra.coe_zero,map_zero]

theorem upperMap_weight (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (p : AddMonoidAlgebra K (face d J)) (a : F.P) :
    (upperMap u J he p).val ∈ d.weight Y.rep a ↔
      ∀ i : face d J, i.val ≠ a → p.coeff i = 0 := by
  constructor
  · intro h i hi
    exact upperMap_detect u he hf i p ((d.split Y.rep).proj_other hi h)
  intro h
  by_cases ha : a ∈ face d J
  · let i : face d J := ⟨a,ha⟩
    have hp : p = single i (p.coeff i) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
      rw [coeff_single]
      by_cases hj : j = i
      · subst j
        rw [Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne hj,h j (fun e => hj (Subtype.ext e))]
    rw [hp,upperMap_single]
    exact Submodule.smul_mem _ _ (he.map_weight (highestVec_weight u (faceToΛ d J i)))
  have hp : p = 0 := by
    exact AddMonoidAlgebra.ext (Finsupp.ext fun i => h i (fun e => ha (e ▸ i.property)))
  rw [hp,map_zero,Subalgebra.coe_zero]
  exact Submodule.zero_mem _

variable [CharP K 2] [IsAlgClosed K] [IsReduced C]

theorem upperMap_surj (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (h : HaboushPowerLift d X Y f) : Function.Surjective (upperMap u J he) := by
  intro v
  let s := d.split Y.rep
  have hv (a : F.P) : ∃ p, (upperMap u J he p).val = s.proj a v.val := by
    by_cases hz : s.proj a v.val = 0
    · exact ⟨0,by rw [map_zero,Subalgebra.coe_zero,hz]⟩
    let w : Y.upperFixed F := ⟨s.proj a v.val,d.upper_proj Y v a⟩
    obtain ⟨ha,hi,c,hc⟩ := restriction_highest_mult_one u h w (s.weight_proj a v.val) hz
    let i : face d J := ⟨a,(hf _).mp hi⟩
    refine ⟨single i c,?_⟩
    rw [upperMap_single]
    exact hc.symm
  choose p hp using hv
  refine ⟨∑ a ∈ s.support v.val, p a,Subtype.ext ?_⟩
  change (Y.upperFixed F).val (upperMap u J he (∑ a ∈ s.support v.val, p a)) = v.val
  rw [map_sum,map_sum]
  exact (Finset.sum_congr rfl fun a _ => hp a).trans (s.sum_proj v.val)

theorem upper (u : d.UpperIso X) (he : PointEquivariant X Y f)
    (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (h : HaboushPowerLift d X Y f) : Nonempty (Upper d J Y) := by
  let e := AlgEquiv.ofBijective (upperMap u J he) ⟨upperMap_inj u he hf,upperMap_surj u he hf h⟩
  refine ⟨⟨e.symm,fun a x => ?_⟩⟩
  obtain ⟨p,rfl⟩ := e.surjective x
  rw [AlgEquiv.symm_apply_apply]
  exact upperMap_weight u he hf p a

end
end PhaseTwo.Orbit
