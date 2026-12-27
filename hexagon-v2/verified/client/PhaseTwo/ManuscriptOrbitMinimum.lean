import PhaseTwo.ManuscriptOrbitContraction
import PhaseTwo.RepLifts
import PhaseTwo.RepFace

/-!
# The least inversion set compatible with one surviving weight

Fix a dominant weight i. Among the involutive normalizers in a closed
orbit closure which reverse i, maximize the height of the image of the
positive root sum. The roots perpendicular to i must be sent to positive
roots. Conjugation improves a simple descent except for a negated root,
where the specialization of the preceding file gives the improvement.
Dominance forces the signs of all the other roots. Hence this procedure
determines a single conjugacy class independently of the closure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector
open CharTwo.AstraSprint.Lines PhaseTwo.Rep PhaseTwo.Interval

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {red : G.Reductive}
    {n m : G.Point K} {w v : F.P ≃ₗ[ℤ] F.P} {x : Null G} {i : F.P}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem signs_of_simple (hs : d.RootSupport) (hi : d.Dominant i)
    (hn : F.Implements n w.toLinearMap) (hw : w i = -i)
    (hp : ∀ a ∈ simpleRoots d.roots, Lattice.pair i (d.coroot a) = 0 → w a ∈ d.roots)
    (a : F.P) (ha : a ∈ d.roots) : w a ∈ d.roots ↔ Lattice.pair i (d.coroot a) = 0 := by
  constructor
  · intro h
    have he : Lattice.pair (w i) (d.coroot (w a)) = Lattice.pair i (d.coroot a) :=
      signed_pair d w.toLinearMap w.symm.toLinearMap w.symm_apply_apply ha h
        (F.normalizerMaps.mul_mem
          (F.normalizerMaps.mul_mem ⟨_,hn⟩ (d.reflection_normalizes _ ha)) ⟨_,hn.inv_equiv⟩) rfl i
    rw [hw,neg_pair] at he
    have h₁ := hi _ ha
    have h₂ := hi _ h
    omega
  intro hzero
  rcases moved_root hs ha hn with h|h
  · exact h
  have haux : ∀ b ∈ d.roots, 0 ≤ d.metric i b ∧ (d.metric i b = 0 → 0 ≤ d.height (w b)) := by
    apply root_induction hs.positive
    · rw [metric_zero_right,map_zero,d.height_zero]
      exact ⟨le_rfl,fun _ => le_rfl⟩
    · rintro b c ⟨hb,hb'⟩ ⟨hc,hc'⟩
      rw [metric_add_right,map_add,d.height_add]
      exact ⟨add_nonneg hb hc,fun hbc => add_nonneg (hb' (by omega)) (hc' (by omega))⟩
    intro b hb
    have hb' := (mem_simpleRoots.mp hb).1
    have hm := d.metric_pair hb' i
    have hpos := d.metric_pos ((d.positive _).mp hb').1
    have hmul := mul_nonneg (hi b hb') hpos.le
    refine ⟨by omega,fun hz => (hs.positive _ (hp b hb ?_)).le⟩
    rw [hz,mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right hpos.ne'
  have hm := d.metric_pair ha i
  rw [hzero,zero_mul] at hm
  have h₁ := (haux a ha).2 (by omega)
  have h₂ := hs.positive _ h
  rw [height] at h₁
  rw [height,neg_pair] at h₂
  omega

theorem unique_signs (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hm : F.Implements m v.toLinearMap)
    (h : ∀ a ∈ d.roots, w a ∈ d.roots ↔ v a ∈ d.roots) : w = v := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hp : ∀ a ∈ d.roots, (w.symm.trans v) a ∈ d.roots := by
    intro a ha
    change v (w.symm a) ∈ d.roots
    rcases moved_root rank.support ha hn.inv_equiv with h₁|h₁
    · exact (h _ h₁).mp (by rwa [w.apply_symm_apply])
    rcases moved_root rank.support h₁ hm with h₂|h₂
    · have h₃ := (h _ h₁).mpr h₂
      rw [map_neg,w.apply_symm_apply] at h₃
      have h₄ := rank.support.positive _ h₃
      have h₅ := rank.support.positive _ ha
      rw [height,neg_pair] at h₄
      rw [height] at h₅
      omega
    rwa [map_neg,neg_neg] at h₂
  exact LinearEquiv.ext fun b => by
    have he := preserves_pos_id red d (hm.mul hn.inv_equiv) hp (w b)
    change v (w.symm (w b)) = w b at he
    rwa [w.symm_apply_apply,eq_comm] at he

theorem minimal_on (hi : d.Dominant i) (ho : On red x n) (hn : F.Implements n w.toLinearMap)
    (hw : w i = -i) :
    ∃ m : G.Point K, On red x m ∧ ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap ∧
      v i = -i ∧ ∀ a ∈ d.roots, v a ∈ d.roots ↔ Lattice.pair i (d.coroot a) = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let P : G.Point K → Prop := fun m => On red x m ∧
    ∃ v : F.P ≃ₗ[ℤ] F.P, F.Implements m v.toLinearMap ∧ v i = -i
  have hp : P n := ⟨ho,w,hn,hw⟩
  obtain ⟨m,⟨hz,u,hu,hu'⟩,v,hm,hmax⟩ := minimum_realized F P
    (fun z => -d.height (z d.rootSum)) ⟨n,hp,w,hn⟩
  have he : u = v := LinearEquiv.ext fun j => DFunLike.congr_fun (hu.unique hm) j
  subst u
  refine ⟨m,hz,v,hm,hu',signs_of_simple rank.support hi hm hu' ?_⟩
  intro a ha hzero
  have ha' := (mem_simpleRoots.mp ha).1
  rcases moved_root rank.support ha' hm with hneg|hneg
  · exact hneg
  have hinv : m*m = 1 := by rw [← sq,hz.square]
  let s := reflEquiv d a ha'
  have hfix : s i = i := by
    change reflEquiv d a ha' i = i
    rw [refl_apply,hzero,zero_smul,sub_zero]
  have hright : d.height (v d.rootSum) < d.height ((s.trans v) d.rootSum) :=
    right_increases rank.support ha' hneg
  by_cases h : v a = -a
  · obtain ⟨q,hq⟩ := compatible_negated rank hd hm hinv ha' h ((rank.rootGroups hd).root a ha')
    have hq' : F.Implements (m*q.n) (s.trans v).toLinearMap := hm.mul q.implements
    have hpm : P (m*q.n) := ⟨on_rank_one hz hm ha' h q hq,s.trans v,hq',by
      change v (s i) = -i
      rw [hfix,hu']⟩
    exact False.elim (hright.not_ge (neg_le_neg_iff.mp (hmax _ hpm (s.trans v) hq')))
  let r := (rank.rootGroups hd).root a ha'
  have hr : F.Implements r.n s.toLinearMap := r.implements
  have hv : F.Implements (m*r.n) (s.trans v).toLinearMap := hm.mul hr
  have hneg' : -(s.trans v).symm a ∈ d.roots := by
    change -(d.rootReflection a (v.symm a)) ∈ d.roots
    rw [action_involutive hm (inv_eq_of_mul_eq_one_right hinv),← map_neg]
    apply rank.support.simple_reflects hd ha hneg
    intro he
    apply h
    exact (neg_neg (v a)).symm.trans (congrArg Neg.neg he.symm)
  have ho' : On red x (r.n * (m*r.n)) := by
    simpa only [r.inv,mul_assoc] using hz.conj r.n
  have hpm : P (r.n * (m*r.n)) := ⟨ho',(s.trans v).trans s,hr.mul hv,by
    change s (v (s i)) = -i
    rw [hfix,hu',map_neg,hfix]⟩
  have hlt := hright.trans (left_increases rank.support hv ha' hneg')
  exact False.elim (hlt.not_ge (neg_le_neg_iff.mp (hmax _ hpm ((s.trans v).trans s) (hr.mul hv))))

end PhaseTwo.ManuscriptOrbit
