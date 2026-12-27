import PhaseTwo.SliceIncidence
import PhaseTwo.IntervalDimension
import PhaseTwo.RepJetOpen
import PhaseTwo.BranchVanish

/-!
# Inclusion of the residual closures

When the large and small reduced branches through a chart point
both map to a single closed subscheme downstairs, étaleness of the
large branch over that subscheme forces the small branch to lie
in the large one. We compare every infinitesimal neighbourhood
and use the domain hypothesis to globalize the inclusion.
-/
namespace PhaseTwo.Interval
noncomputable section
open PhaseTwo.Multiplicity
set_option autoImplicit false

variable {K A P C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P]
    [Algebra K P] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [Algebra.FiniteType K S] [IsDomain S]
    {φ : A →ₐ[K] P} {p : A →ₐ[K] C} {g : P →ₐ[K] R} {i : C →ₐ[K] R}
    {g₀ : P →ₐ[K] S} {k : R →ₐ[K] K} {k₀ : S →ₐ[K] K}

theorem branch_inclusion (hp : Function.Surjective p) (hφ : JetAt φ (k.comp g))
    (hi : JetAt i k) (he : i.comp p = g.comp φ) (hk : k₀.comp g₀ = k.comp g)
    (h₀ : RingHom.ker p ≤ RingHom.ker (g₀.comp φ)) :
    RingHom.ker g ≤ RingHom.ker g₀ := by
  let i₀ := AlgHom.liftOfSurjective p hp (g₀.comp φ) h₀
  have he₀ : i₀.comp p = g₀.comp φ := AlgHom.liftOfSurjective_comp _ _ _ _
  have hki : k₀.comp i₀ = k.comp i := by
    apply AlgHom.ext
    intro c
    obtain ⟨b,rfl⟩ := hp c
    change k₀ ((i₀.comp p) b) = k ((i.comp p) b)
    rw [he₀,he]
    exact DFunLike.congr_fun hk _
  intro b hb
  rw [RingHom.mem_ker] at hb ⊢
  have hv : Branch.Vanish k₀ (g₀ b) := by
    intro e
    cases e with
    | zero => simp
    | succ e =>
      let j := jet k₀ e
      let t := residue k₀ e
      have ht : t.comp j = k₀ := residue_comp _ _
      obtain ⟨a,⟨ha,ha'⟩,_⟩ := hi _ t (residue_nil _ _) (j.comp i₀)
        (by rw [← AlgHom.comp_assoc,ht,hki])
      have htg : t.comp (j.comp g₀) = k.comp g := by
        rw [← AlgHom.comp_assoc,ht,hk]
      have hag : a.comp g = j.comp g₀ := by
        apply (hφ _ t (residue_nil _ _) ((j.comp g₀).comp φ)
          (by rw [← AlgHom.comp_assoc,htg])).unique
        · exact ⟨by rw [← AlgHom.comp_assoc,ha],by
            rw [AlgHom.comp_assoc,← he,← AlgHom.comp_assoc,ha',AlgHom.comp_assoc,
              he₀,AlgHom.comp_assoc]⟩
        exact ⟨htg,rfl⟩
      rw [← jet_eq_zero]
      change (j.comp g₀) b = 0
      rw [← hag,AlgHom.comp_apply,hb,map_zero]
  let := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨t,ht,he'⟩ := hv.factor
  exact (mul_eq_zero.mp he').resolve_left (fun ht' => by
    rw [ht',map_zero] at ht
    exact zero_ne_one ht)

end
end PhaseTwo.Interval
