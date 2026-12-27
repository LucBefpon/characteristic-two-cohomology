import PhaseTwo.RepJetAdic
import PhaseTwo.MultiplicityLocalPowers
import CharTwo.VertexCharacters

/-!
# Descent of an étale chart to the reduced inverse image

Lift against high universal jets at the target point and compose with the
test map. Uniqueness makes this the original lift. A relation nilpotent
modulo the pulled-back ideal therefore vanishes by the adic power estimate.
This proof uses only the infinitesimal lifting definition at the marked point.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]

variable {D : Type} [CommRing D] [Algebra K D] {z : D →ₐ[K] K} {a : A →ₐ[K] D}
    {b : S →ₐ[K] D} {f : R →ₐ[K] S} {p : R →ₐ[K] A} {q : S →ₐ[K] B}
    {φ : A →ₐ[K] B} {u : B →ₐ[K] K}

theorem ideal_lift_order (h : b.comp f = a.comp p) {s : S}
    (hs : s ∈ (RingHom.ker p).map f) : b s = 0 := by
  have hl : (RingHom.ker p).map f ≤ RingHom.ker b := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change (b.comp f) r = 0
    rw [h,AlgHom.comp_apply,RingHom.mem_ker.mp hr,map_zero]
  exact hl hs

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced A]

theorem jet_lift_order (hf : JetAt f (u.comp q)) (he : q.comp f = φ.comp p)
    (hz : IsNilpotent (RingHom.ker z)) (ha : z.comp a = u.comp φ)
    (hb : z.comp b = u.comp q) (hba : b.comp f = a.comp p) {s : S}
    (hs : s ∈ ((RingHom.ker p).map f).radical) : b s = 0 := by
  let x := u.comp φ
  let : Nontrivial A := ⟨0,1,fun h => zero_ne_one ((map_zero x).symm.trans
    ((congrArg x h).trans (map_one x)))⟩
  let : CharP A 2 := charP_of_injective_ringHom (algebraMap K A).injective _
  obtain ⟨e,hse⟩ := hs
  obtain ⟨n,hn⟩ := hz
  change (RingHom.ker z)^n = ⊥ at hn
  obtain ⟨m,hm,hm'⟩ := adic_power K (RingHom.ker x) n e
  have hzm : (RingHom.ker z)^(m+1) = ⊥ := le_bot_iff.mp
    ((Ideal.pow_le_pow_right (by omega : n ≤ m+1)).trans hn.le)
  obtain ⟨d,hd,hd'⟩ := factor_jet ha hzm
  have he' : (residue x m).comp ((jet x m).comp p) = (u.comp q).comp f := by
    rw [AlgHom.comp_assoc,he]
    rfl
  obtain ⟨t,⟨ht,ht'⟩,_⟩ := hf _ (residue x m) (residue_nil x m) ((jet x m).comp p) he'
  have hdt : d.comp t = b := by
    have hv : z.comp (a.comp p) = (u.comp q).comp f := by
      rw [← hba,← AlgHom.comp_assoc,hb]
    apply (hf _ z ⟨n,hn⟩ (a.comp p) hv).unique _ ⟨hb,hba⟩
    exact ⟨by rw [← AlgHom.comp_assoc,hd',ht],
      by rw [AlgHom.comp_assoc,ht',← AlgHom.comp_assoc,hd]⟩
  obtain ⟨v,hv⟩ := jet_surj x m (t s)
  have hv' : v^e ∈ (RingHom.ker x)^(m+1) := by
    rw [← jet_eq_zero,map_pow,hv,← map_pow]
    exact ideal_lift_order ht' hse
  have hav := preserves_power ha n (hm' v hv')
  rw [hn,Ideal.mem_bot] at hav
  rw [← hdt,AlgHom.comp_apply,← hv,← AlgHom.comp_apply,hd]
  exact hav


omit [CharP K 2] [IsAlgClosed K] in
theorem unit_from_residue (hz : IsNilpotent (RingHom.ker z)) {d : D} (hd : z d ≠ 0) :
    IsUnit d := by
  let t := d * algebraMap K D (z d)⁻¹
  have h : 1 - t ∈ RingHom.ker z := by
    rw [RingHom.mem_ker,map_sub,map_one,show t = _ from rfl,map_mul,z.commutes,
      Algebra.algebraMap_self_apply,mul_inv_cancel₀ hd,sub_self]
  have hn : IsNilpotent (1 - t) := by
    obtain ⟨n,hn⟩ := hz
    change (RingHom.ker z)^n = ⊥ at hn
    have hm := Ideal.pow_mem_pow h n
    exact ⟨n,Ideal.mem_bot.mp (hn ▸ hm)⟩
  have hu : IsUnit t := by simpa using hn.isUnit_one_sub
  exact isUnit_of_mul_isUnit_left hu

theorem jet_reduced_near (hf : JetAt f (u.comp q)) (he : q.comp f = φ.comp p)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : ∀ s ∈ RingHom.ker q, ∃ t, (u.comp q) t ≠ 0 ∧
      t*s ∈ ((RingHom.ker p).map f).radical) : JetAt φ u := by
  intro D _ _ z hz a ha
  have hv : z.comp (a.comp p) = (u.comp q).comp f := by
    rw [← AlgHom.comp_assoc,ha,AlgHom.comp_assoc,AlgHom.comp_assoc,he]
  obtain ⟨b,⟨hb,hba⟩,hu⟩ := hf _ z hz _ hv
  have hk : RingHom.ker q ≤ RingHom.ker b := by
    intro s hs
    obtain ⟨t,ht,hr'⟩ := hr s hs
    have hu := unit_from_residue hz (d := b t) (by
      change (z.comp b) t ≠ 0
      rwa [hb])
    change b s = 0
    apply hu.mul_left_cancel
    rw [mul_zero,← map_mul]
    exact jet_lift_order hf he hz ha hb hba hr'
  let t := AlgHom.liftOfSurjective q hq b hk
  have ht : t.comp q = b := AlgHom.liftOfSurjective_comp q hq b hk
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro y
    obtain ⟨s,rfl⟩ := hq y
    exact DFunLike.congr_fun (show (z.comp t).comp q = u.comp q by
      rw [AlgHom.comp_assoc,ht,hb]) s
  · apply AlgHom.ext
    intro y
    obtain ⟨r,rfl⟩ := hp y
    exact DFunLike.congr_fun (show (t.comp φ).comp p = a.comp p by
      rw [AlgHom.comp_assoc,← he,← AlgHom.comp_assoc,ht,hba]) r
  rintro t' ⟨h1,h2⟩
  have ht' : t'.comp q = b := hu _ ⟨by rw [← AlgHom.comp_assoc,h1],
    by rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc,h2]⟩
  apply AlgHom.ext
  intro y
  obtain ⟨s,rfl⟩ := hq y
  exact DFunLike.congr_fun (ht'.trans ht.symm) s

theorem jet_reduced (hf : JetAt f (u.comp q)) (he : q.comp f = φ.comp p)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hr : RingHom.ker q ≤ ((RingHom.ker p).map f).radical) : JetAt φ u :=
  jet_reduced_near hf he hp hq (fun s hs => ⟨1,by rw [map_one];exact one_ne_zero,
    by rw [one_mul]; exact hr hs⟩)

omit [CharP K 2] [Algebra.FiniteType K A] [IsReduced A] in
theorem jet_radical_of_points [Algebra.FiniteType K S] (hp : Function.Surjective p)
    (hh : ∀ (v : S →ₐ[K] K) (w : A →ₐ[K] K), v.comp f = w.comp p →
      ∃ t : B →ₐ[K] K, t.comp q = v) :
    RingHom.ker q ≤ ((RingHom.ker p).map f).radical := by
  intro s hs
  apply (Vertex.vanishes_iff_radical K _ s).mp
  intro v hv
  have hk : RingHom.ker p ≤ RingHom.ker (v.comp f) :=
    fun _ h => hv (Ideal.mem_map_of_mem f h)
  obtain ⟨t,ht⟩ := hh v _ (AlgHom.liftOfSurjective_comp p hp (v.comp f) hk).symm
  rw [← ht,AlgHom.comp_apply,RingHom.mem_ker.mp hs,map_zero]

theorem jet_reduced_points [Algebra.FiniteType K S]
    (hf : JetAt f (u.comp q)) (he : q.comp f = φ.comp p)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hh : ∀ (v : S →ₐ[K] K) (w : A →ₐ[K] K), v.comp f = w.comp p →
      ∃ t : B →ₐ[K] K, t.comp q = v) : JetAt φ u :=
  jet_reduced hf he hp hq (jet_radical_of_points hp hh)

theorem jet_reduced_open [Algebra.FiniteType K S]
    (hf : JetAt f (u.comp q)) (he : q.comp f = φ.comp p)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    {t : S} (ht : (u.comp q) t ≠ 0)
    (hh : ∀ (v : S →ₐ[K] K) (w : A →ₐ[K] K), v t ≠ 0 → v.comp f = w.comp p →
      ∃ z : B →ₐ[K] K, z.comp q = v) : JetAt φ u := by
  refine jet_reduced_near hf he hp hq (fun s hs => ⟨t,ht,?_⟩)
  apply (Vertex.vanishes_iff_radical K _ (t*s)).mp
  intro v hv
  rw [map_mul]
  by_cases hv' : v t = 0
  · rw [hv',zero_mul]
  have hk : RingHom.ker p ≤ RingHom.ker (v.comp f) :=
    fun _ h => hv (Ideal.mem_map_of_mem f h)
  obtain ⟨l,hl⟩ := hh v _ hv' (AlgHom.liftOfSurjective_comp p hp (v.comp f) hk).symm
  have h0 : v s = 0 := by rw [← hl,AlgHom.comp_apply,RingHom.mem_ker.mp hs,map_zero]
  rw [h0,mul_zero]

end PhaseTwo.Rep
