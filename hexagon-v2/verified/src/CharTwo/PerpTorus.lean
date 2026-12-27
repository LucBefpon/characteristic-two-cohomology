import CharTwo.PerpProjection

/-! # The kernel of a primitive character as an embedded torus -/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r s : ℕ} (T : G.Torus r) {a : Lattice r} (D : Cut a)

theorem restrict_laurent (f : Lattice r →ₗ[ℤ] Lattice s) :
    LaurentFamily (T.τ.comp (pullPoints K f)) := by
  classical
  intro b
  obtain ⟨S,c,hc⟩ := T.regular b
  refine ⟨S.image f,fun j => ∑ i ∈ S with f i = j, c i,fun t => ?_⟩
  rw [MonoidHom.comp_apply,hc]
  simp only [character_pull]
  apply Eq.symm
  apply Finset.sum_image'
  intro i hi
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

def cutTorus : G.Torus D.rank :=
  ofCoordinates _ (T.restrict_laurent D.restrict) (fun i =>
    ⟨T.charLift (D.sectionMap (unitVector i)),fun t => by
      rw [MonoidHom.comp_apply,T.charLift_eval,character_pull,D.right,character_unit]⟩)

theorem cut_apply (t : TorusPoints K D.rank) :
    (T.cutTorus D).τ t = T.τ (pullPoints K D.restrict t) := rfl

theorem cut_sub : (T.cutTorus D).τ.range ≤ T.τ.range := by
  rintro _ ⟨t,rfl⟩
  exact ⟨_,rfl⟩

theorem cut_mem {t : TorusPoints K r} (ht : character a t = 1) :
    T.τ t ∈ (T.cutTorus D).τ.range :=
  ⟨_,congrArg T.τ (D.recover ht)⟩

theorem cut_lie : subgroupLie (T.cutTorus D).τ.range ≤ subgroupLie T.τ.range :=
  fun _ hx b hb => hx b (fun g hg => hb g (T.cut_sub D hg))

theorem cut_dChar {x : G.lie} (hx : x ∈ subgroupLie (T.cutTorus D).τ.range) (b : Lattice r) :
    (T.cutTorus D).dChar (D.restrict b) x = T.dChar b x := by
  apply (T.cutTorus D).dChar_eq hx (z := T.charLift b)
  intro t
  rw [cut_apply,T.charLift_eval,character_pull]

variable [Infinite K]
theorem realizes_tangent (f : Lattice r →+ K) :
    ∃ x ∈ subgroupLie T.τ.range, ∀ b : Lattice r, T.dChar b x = f b := by
  let H := fun i => T.cocharacterTangent (unitVector i)
  have ht (i) : H i ∈ subgroupLie T.τ.range :=
    (T.cocharacter_velocity (unitVector i)).choose_spec.toral
  have hp (i) (b : Lattice r) : T.dChar b (H i) = (b i : K) :=
    ((T.cocharacter_velocity (unitVector i)).choose_spec.pairing b).trans (congrArg (Int.cast (R := K)) (pair_unit b i))
  refine ⟨∑ i, f (unitVector i) • H i,Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (ht i)),fun b => ?_⟩
  conv_rhs => rw [← sum_unit b,map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,hp,map_zsmul,zsmul_eq_mul,smul_eq_mul,mul_comm]

theorem cut_tangent :
    subgroupLie (T.cutTorus D).τ.range = subgroupLie T.τ.range ⊓ LinearMap.ker (T.dChar a) := by
  apply le_antisymm
  · intro x hx
    refine ⟨T.cut_lie D hx,LinearMap.mem_ker.mpr ?_⟩
    rw [← T.cut_dChar D hx,D.kills,(T.cutTorus D).dChar_zero hx]
  rintro x ⟨hx,hk⟩
  let f := (T.differentialAt x hx).comp D.sectionMap.toAddMonoidHom
  obtain ⟨y,hy,he⟩ := (T.cutTorus D).realizes_tangent f
  have ht : y = x := by
    apply sub_eq_zero.mp
    apply T.dChar_detect (Submodule.sub_mem _ (T.cut_lie D hy) hx)
    intro b
    rw [map_sub,sub_eq_zero,← T.cut_dChar D hy,he]
    change T.differentialAt x hx (D.sectionMap (D.restrict b)) = T.differentialAt x hx b
    obtain ⟨z,hz⟩ := D.lift b
    have hu : T.differentialAt x hx a = 0 := hk
    rw [hz,map_sub,map_zsmul,hu,smul_zero,sub_zero]
  rwa [← ht]

end
end CharTwo.AffineGroup.Torus
