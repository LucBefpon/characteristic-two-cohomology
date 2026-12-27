import PhaseTwo.MultiplicityLocalJets

/-!
# The lifting criterion via common finite-order images

For every order choose an algebra receiving a map from the target,
with exactly the same image from the source, such that both kernels are
contained in the prescribed powers of the point ideals. Lifts across
nilpotent augmentations then exist uniquely.
-/
namespace PhaseTwo.InvariantJet
noncomputable section
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A B C S T D : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
    [CommRing S] [CommRing T] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K C]
    [Algebra K S] [Algebra K T] [Algebra K D]
    {i : B →ₐ[K] A} {j : S →ₐ[K] C} {f : A →ₐ[K] C} {h : B →ₐ[K] S}
    {x : C →ₐ[K] K} {y : S →ₐ[K] K}

theorem lift_compare (v : S →ₐ[K] T) (hr : v.range ≤ (v.comp h).range)
    {n : ℕ} (hs : RingHom.ker v ≤ (RingHom.ker y)^(n+1))
    (hb : RingHom.ker (v.comp h) ≤ (RingHom.ker (y.comp h))^(n+1))
    (z : D →ₐ[K] K) (hz : (RingHom.ker z)^(n+1) = ⊥)
    (p : B →ₐ[K] D) (hp : z.comp p = y.comp h) :
    ∃! q : S →ₐ[K] D, z.comp q = y ∧ q.comp h = p := by
  let l := v.codRestrict (v.comp h).range (fun s => hr ⟨s,rfl⟩)
  let r := (v.comp h).rangeRestrict
  have hr' : Function.Surjective r := AlgHom.rangeRestrict_surjective _
  have hl : l.comp h = r := by
    apply AlgHom.ext
    intro b
    exact Subtype.ext rfl
  have hk : RingHom.ker r ≤ RingHom.ker p := by
    intro b ha
    have he : (v.comp h) b = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
    have hv := preserves_power hp (n+1) (hb (RingHom.mem_ker.mpr he))
    rw [hz,Ideal.mem_bot] at hv
    exact hv
  let w := AlgHom.liftOfSurjective r hr' p hk
  have hw : (w.comp l).comp h = p := by
    rw [AlgHom.comp_assoc,hl]
    exact AlgHom.liftOfSurjective_comp r hr' p hk
  have ha (s : S) : ∃ b, l (h b) = l s ∧ h b - s ∈ (RingHom.ker y)^(n+1) := by
    obtain ⟨b,hb⟩ := hr' (l s)
    have he : l (h b) = l s := hb
    exact ⟨b,he,hs (by rw [RingHom.mem_ker,map_sub,sub_eq_zero]; exact congrArg Subtype.val he)⟩
  refine ⟨w.comp l,⟨?_,hw⟩,?_⟩
  · apply AlgHom.ext
    intro s
    obtain ⟨b,he,hb⟩ := ha s
    have hy : y (h b) = y s := by
      have hv := (Ideal.pow_le_self (show n+1 ≠ 0 by omega)) hb
      rwa [RingHom.mem_ker,map_sub,sub_eq_zero] at hv
    change z (w (l s)) = _
    rw [← he]
    change z (((w.comp l).comp h) b) = _
    rw [hw,← AlgHom.comp_apply z p,hp]
    exact hy
  rintro q ⟨hq,hq'⟩
  apply AlgHom.ext
  intro s
  obtain ⟨b,he,hb⟩ := ha s
  have hv := preserves_power hq _ hb
  rw [hz,Ideal.mem_bot,map_sub,sub_eq_zero] at hv
  change q s = w (l s)
  rw [← he,← hv,← AlgHom.comp_apply q h,hq',← hw]
  rfl

end
end PhaseTwo.InvariantJet

