import CharTwo.SymbolTorusConjugate
import CharTwo.VertexTorusTransport

/-!
# Torus-fixed projective lines and the normalizer

Two lines in the same projective orbit fixed by a self-centralizing
torus differ by an element of its normalizer. The adjustment takes
place inside the neutral component of a line stabilizer.
-/
namespace CharTwo.AffineGroup.Torus
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup V] [Module K V] {π : Action K (G.Point K) V} {x y : V}
    {r : ℕ} {T : G.Torus r}

theorem SelfCentralizing.moved (hc : T.SelfCentralizing) (g : G.Point K) :
    (T.moved g).SelfCentralizing := by
  intro v hv
  have hw : T.Weight 0 (localAd g v) := by
    intro t
    have he := hv t
    rw [moved_apply] at he
    rw [← localAd_mul,show T.τ t*g = g*(g⁻¹*T.τ t*g) by
      simp only [mul_assoc,mul_inv_cancel_left],localAd_mul,he,map_smul]
  have hm : localAd g⁻¹ (localAd g v) ∈ subgroupLie (T.moved g).τ.range := by
    intro b hb
    rw [localAd,inv_inv,Hom.tangent_apply]
    apply hc _ hw
    intro z hz
    rw [← Hom.point_eval,conjugate_at]
    exact hb _ ((T.moved_mem _ _).mp hz)
  rwa [← localAd_mul,inv_mul_cancel,localAd_one] at hm

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem SelfCentralizing.adjust (hc : T.SelfCentralizing) (s : G.Smooth) : T.Adjust := by
  intro B hB ht g hg
  have hl : T.τ.range ≤ neutral B := subset_neutral ht T.connected_points T.τ.range.one_mem
  let S := T.moved g
  have hs : S.τ.range ≤ neutral B :=
    subset_neutral (T.moved_le g hg) S.connected_points S.τ.range.one_mem
  obtain ⟨h,hh,he⟩ := S.conjugacy s T (neutral_closed hB) (neutral_connected B) hs hl
    ((hc.moved _).powerBound s hs) (hc.powerBound s hl)
  refine ⟨h,neutral_le _ hh,Subgroup.mem_normalizer_iff''.mpr fun x => ?_⟩
  rw [T.moved_mem g x,he,mul_inv_rev]
  simp only [mul_assoc]

theorem normalizer_line (T : G.Torus r) (s : G.Smooth)
    (hc : T.SelfCentralizing) (reg : Flag.RegularCoefficients π)
    (hx : T.τ.range ≤ Projective.line π x) (hy : T.τ.range ≤ Projective.line π y)
    (hor : ∃ g : G.Point K, ∃ c : K, c ≠ 0 ∧ y = c • π g x) :
    ∃ n : G.Point K, (∀ t, t ∈ T.τ.range ↔ n⁻¹*t*n ∈ T.τ.range) ∧
      ∃ c : K, c ≠ 0 ∧ y = c • π n x := by
  obtain ⟨g,c,hc',he⟩ := hor
  by_cases hn : x = 0
  · exact ⟨1,fun _ => by rw [inv_one,one_mul,mul_one],
      1,one_ne_zero,by rw [he,hn,map_zero,map_zero,smul_zero,smul_zero]⟩
  have hm : y ≠ 0 := by rw [he];exact smul_ne_zero hc' (action_nonzero _ hn _)
  obtain ⟨n,hN,d,hd⟩ := (hc.adjust s).line reg hx hy hn hm ⟨g,c,he⟩
  exact ⟨n,Subgroup.mem_normalizer_iff''.mp hN,d,
    fun hz => hm (by rw [hd,hz,zero_smul]),hd⟩

end
end CharTwo.AffineGroup.Torus
