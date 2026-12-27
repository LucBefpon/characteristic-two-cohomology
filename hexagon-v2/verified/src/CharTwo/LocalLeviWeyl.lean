import CharTwo.LocalLeviCascade

/-!
# Simultaneous normalizer elements for the two tori

Use exactly the same product of rank-one representatives on both
sides of the immersion. The integral action on the smaller character
lattice is an equivalence on that full lattice, including its central
directions.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} (L : LeviInput p a)

def reflectionMap (b : F.P) : Module.End ℤ (Lattice L.rank) where
  toFun x := x - Lattice.pair x (L.y (L.restrict b)) • L.restrict b
  map_add' x y := by rw [add_pair,add_smul,add_sub_add_comm]
  map_smul' z x := by rw [smul_pair,mul_smul,smul_sub];rfl

theorem reflectionMap_apply (b : F.P) (x : Lattice L.rank) :
    L.reflectionMap b x = x - Lattice.pair x (L.y (L.restrict b)) • L.restrict b := rfl

theorem reflectionMap_twice [Infinite K] (hb : b ∈ d.perp d.roots a) :
    Function.Involutive (L.reflectionMap b) := by
  intro x
  rw [reflectionMap_apply,reflectionMap_apply,sub_pair,smul_pair,L.diagonal hb,
    show ∀ n : ℤ, n-n*2 = -n from fun n => by omega,neg_smul,sub_neg_eq_add,sub_add_cancel]

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble) (h : p.RootSpaces)

theorem implements (hb : b ∈ d.perp d.roots a) :
    (L.flag hf r hr h).Implements (L.n hb) (L.reflectionMap b) := by
  intro t
  refine ⟨_,L.conjugation hb t,fun i => ?_⟩
  change character (L.reflectionMap b (show Lattice L.rank from i)) (show TorusPoints K L.rank from t) =
    character (show Lattice L.rank from i) ((show TorusPoints K L.rank from t) *
      (cocharacter (L.y (L.restrict b)) (character (L.restrict b) t))⁻¹)
  rw [reflectionMap_apply,sub_eq_add_neg,character_add,character_neg,character_smul,
    character_mul,character_inv,character_pair]

theorem joint_action {C : Finset F.P} (hc : C ⊆ d.perp d.roots a) (ho : d.OrthogonalSet C) :
    ∃ (n : L.D.Point K) (w : Lattice L.rank ≃ₗ[ℤ] Lattice L.rank),
      F.Implements (L.i.point n) (d.actionSet C) ∧
      (L.flag hf r hr h).Implements n w.toLinearMap := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨1,LinearEquiv.refl ℤ _,?_,Implements.one⟩
    have he : d.actionSet ∅ = 1 := by
      apply LinearMap.ext
      intro x
      rw [actionSet_apply,reflectSum,Finset.sum_empty,sub_zero]
      rfl
    rw [map_one,he]
    exact Implements.one
  | @insert b C hn ih =>
    have hs : C ⊆ insert b C := Finset.subset_insert _ _
    have hb := Finset.mem_insert_self b C
    obtain ⟨n,w,hn',hw⟩ := ih (hs.trans hc) (ho.subset hs)
    have hp (c : F.P) (hc : c ∈ C) := ho.perp c (hs hc) b hb (fun e => hn (e ▸ hc))
    have he : d.actionSet (insert b C) = d.rootReflection b * d.actionSet C :=
      LinearMap.ext fun x => (step_degree (ho.sub hb) hp x).1
    refine ⟨L.n (hc hb) * n,w.trans (LinearEquiv.ofInvolutive _ (L.reflectionMap_twice (hc hb))),
      ?_,(L.implements hf r hr h (hc hb)).mul hw⟩
    rw [map_mul,L.incl_n,he]
    exact (p.root b _).implements.mul hn'

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
