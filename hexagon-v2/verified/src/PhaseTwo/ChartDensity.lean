import PhaseTwo.ChartModel
import PhaseTwo.BranchVanish

/-!
# A pointed chart meets every dense open of a passing subvariety

If the conclusion failed, a power of a nonzero regular function
would belong to the ideal of the scheme-theoretic pullback. Lifting
to all orders would make the power vanish in the local ring, impossible
in a domain.
-/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]

variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {f : R →ₐ[K] B} {g : B →ₐ[K] C}

variable [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C] [IsDomain C]

theorem meet (hf : JetAt f y) {p : R →ₐ[K] C} (hp : Function.Surjective p)
    (he : y.comp f = z.comp p) {a : C} (ha : a ≠ 0) :
    ∃ (v : B →ₐ[K] K) (w : C →ₐ[K] K), v.comp f = w.comp p ∧ w a ≠ 0 := by
  obtain ⟨r,rfl⟩ := hp a
  by_contra! h
  have hr : f r ∈ ((RingHom.ker p).map f).radical := by
    apply (Vertex.vanishes_iff_radical K _ _).mp
    intro v hv
    have hk : RingHom.ker p ≤ RingHom.ker (v.comp f) :=
      fun _ hm => hv (Ideal.mem_map_of_mem f hm)
    let w := AlgHom.liftOfSurjective p hp (v.comp f) hk
    have hw : w.comp p = v.comp f := AlgHom.liftOfSurjective_comp _ _ _ _
    exact (DFunLike.congr_fun hw.symm r).trans (h v w hw.symm)
  obtain ⟨e,hr⟩ := hr
  have hz : Branch.Vanish z (p r ^ e) := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hh : (residue z n).comp ((jet z n).comp p) = y.comp f := he.symm
      obtain ⟨b,⟨_,hb⟩,_⟩ := hf _ (residue z n) (residue_nil z n) _ hh
      have he' := ideal_lift_order hb hr
      rw [← map_pow] at he'
      rw [← jet_eq_zero,← map_pow p]
      exact (DFunLike.congr_fun hb.symm _).trans he'
  let := Algebra.FiniteType.isNoetherianRing K C
  obtain ⟨t,ht,he⟩ := hz.factor
  exact mul_ne_zero (fun h => zero_ne_one ((map_zero z).symm.trans (h ▸ ht)))
    (pow_ne_zero e ha) he

theorem meet_dense (hf : JetAt f y) {p : R →ₐ[K] C} (hp : Function.Surjective p)
    (he : y.comp f = z.comp p) (P : (C →ₐ[K] K) → Prop)
    (hP : ∃ a : C, a ≠ 0 ∧ ∀ w : C →ₐ[K] K, w a ≠ 0 → P w)
    {a : C} (ha : a ≠ 0) :
    ∃ (v : B →ₐ[K] K) (w : C →ₐ[K] K), v.comp f = w.comp p ∧ P w ∧ w a ≠ 0 := by
  obtain ⟨b,hb,hb'⟩ := hP
  obtain ⟨v,w,hw,hw'⟩ := meet hf hp he (mul_ne_zero hb ha)
  rw [map_mul] at hw'
  exact ⟨v,w,hw,hb' w (left_ne_zero_of_mul hw'),right_ne_zero_of_mul hw'⟩

end
end PhaseTwo.Chart
