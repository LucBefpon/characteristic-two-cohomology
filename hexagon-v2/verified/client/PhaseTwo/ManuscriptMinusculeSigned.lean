import PhaseTwo.ManuscriptMinusculeCubic

/-!
# Pinned representatives and the signed root coordinate functionals
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b μ lam ν : F.P} {x y f : A}

open CharTwo.Extension2C.ParabolicSubalgebra
variable {w : Module.End ℤ F.P} {g : G.Point K} {i j : ↥d.signedRoots}

omit [Algebra.FiniteType K A] in
theorem lift (hp : Pinned p) (hw : w ∈ d.reflections) :
    ∃ g : G.Point K, F.Implements g w ∧ Permutes p g w := by
  induction hw using Submonoid.closure_induction with
  | mem s hs =>
    obtain ⟨a,ha,rfl⟩ := hs
    exact ⟨_,(p.root a ha).implements,all_action hp.spaces hp.nd hp.coherent a ha⟩
  | one =>
    refine ⟨1,fun t => ⟨t,by simp,fun _ => rfl⟩,fun a ha => ⟨ha,?_⟩⟩
    exact localAd_one _
  | mul s t _ _ hs ht =>
    obtain ⟨g,hg,hg'⟩ := hs
    obtain ⟨k,hk,hk'⟩ := ht
    exact ⟨g*k,hg.mul hk,hg'.mul hk'⟩

theorem project (hw : w ∈ d.reflections) (hg : F.Implements g w) (a : F.P) (x : G.lie) :
    d.weightProj (w a) (localAd g x) = localAd g (d.weightProj a x) := by
  rw [← d.adSplit.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hb := d.weightProj_weight b x
  change d.weightProj (w a) (localAd g (d.weightProj b x)) =
    localAd g (d.weightProj a (d.weightProj b x))
  by_cases h : a = b
  · subst b
    rw [d.weightProj_same hb,d.weightProj_same (hg.adjoint hb)]
  rw [d.weightProj_other h hb,d.weightProj_other (fun he => h (reflections_injective d hw he))
    (hg.adjoint hb),map_zero]

theorem coord_exists (hp : Pinned p) (i : ↥d.signedRoots) (v : G.lie) :
    ∃ r : K, d.weightProj (-i.val) v = r • rootVec p i.val i.property := by
  rcases (d.mem_signedRoots _).mp i.property with h|h
  · rw [rootVec_of_pos p h]
    exact hp.spaces.minus _ h _ (d.weightProj_weight _ _)
  have hi : i.val ∉ d.roots := fun h' => hp.spaces.support.signed.asymmetric h' h
  unfold rootVec
  rw [dite_eq_right hi]
  exact hp.spaces.plus _ h _ (d.weightProj_weight _ _)

def coord (hp : Pinned p) (i : ↥d.signedRoots) : G.lie →ₗ[K] K where
  toFun v := (coord_exists hp i v).choose
  map_add' u v := by
    apply smul_left_injective K (rootVec_ne p hp.spaces i.property)
    dsimp only
    rw [add_smul,← (coord_exists hp i u).choose_spec,← (coord_exists hp i v).choose_spec,
      ← (coord_exists hp i (u+v)).choose_spec,map_add]
  map_smul' r v := by
    apply smul_left_injective K (rootVec_ne p hp.spaces i.property)
    dsimp only
    rw [RingHom.id_apply,smul_eq_mul,mul_smul,← (coord_exists hp i v).choose_spec,
      ← (coord_exists hp i (r • v)).choose_spec,map_smul]

theorem coord_spec (hp : Pinned p) (i : ↥d.signedRoots) (v : G.lie) :
    d.weightProj (-i.val) v = coord hp i v • rootVec p i.val i.property :=
  (coord_exists hp i v).choose_spec

end
end PhaseTwo.ManuscriptMinuscule
