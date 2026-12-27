import PhaseTwo.ManuscriptIntervalKernel

/-! # Corollary 9.4. The universal property after shrinking -/

namespace PhaseTwo.ManuscriptInterval
noncomputable section
open CharTwo CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.Chart
open PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open CharTwo.ExtensionA204.IntegrationDischarge
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000

variable {K A B S T U V : Type} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [CommRing U] [Algebra K U] [CommRing V] [Algebra K V]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T} {r : U →ₐ[K] V}
    {f : A →ₐ[K] U} {g : B →ₐ[K] V} {j : S →ₐ[K] U} {k : T →ₐ[K] V}
    {x : B →ₐ[K] K} {y : T →ₐ[K] K} {v : V →ₐ[K] K}

def restrictOpen (r : U →ₐ[K] V) (s : U) :
    Localization.Away s →ₐ[K] Localization.Away (r s) :=
  awayLiftAlgHom ((loc K (r s)).comp r) (loc_unit K (r s))

theorem restrictOpen_loc (r : U →ₐ[K] V) (s : U) :
    (restrictOpen r s).comp (loc K s) = (loc K (r s)).comp r :=
  loc_eval _

theorem pullback {d s : U} (hp : Function.Surjective p) (hr : Function.Surjective r)
    (he : g.comp p = r.comp f) (hd : ∀ b, r b = 0 → d*b ∈ (RingHom.ker p).map f)
    (hs : IsUnit (loc K s d)) :
    Cartesian ((loc K s).comp f) p ((loc K (r s)).comp g) (restrictOpen r s) := by
  refine ⟨by rw [AlgHom.comp_assoc,he,← AlgHom.comp_assoc (restrictOpen r s),
    restrictOpen_loc,AlgHom.comp_assoc],?_⟩
  intro E _ _ a b hab
  let c := b.comp (loc K s)
  have hc : a.comp p = c.comp f := hab
  have hk : (RingHom.ker p).map f ≤ RingHom.ker c := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change (c.comp f) t = 0
    rw [← hc,AlgHom.comp_apply,RingHom.mem_ker.mp ht,map_zero]
  have he' : RingHom.ker r ≤ RingHom.ker c := by
    intro t ht
    apply RingHom.mem_ker.mpr
    have h : c (d*t) = 0 := hk (hd _ ht)
    apply (show IsUnit (c d) from hs.map b).mul_left_cancel
    rw [← map_mul,h,mul_zero]
  let w := AlgHom.liftOfSurjective r hr c he'
  have hw : w.comp r = c := AlgHom.liftOfSurjective_comp _ _ _ _
  have hu : IsUnit (w (r s)) := by
    rw [← AlgHom.comp_apply,hw]
    exact (loc_unit K s).map b
  let l := awayLiftAlgHom w hu
  have hl : l.comp (loc K (r s)) = w := loc_eval _
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · rw [← AlgHom.comp_assoc,hl]
    apply AlgHom.ext
    intro t
    obtain ⟨u,rfl⟩ := hp t
    change w ((g.comp p) u) = (a.comp p) u
    rw [he,hc,← AlgHom.comp_apply,← AlgHom.comp_assoc w,hw]
  · apply loc_ext
    rw [AlgHom.comp_assoc,restrictOpen_loc,← AlgHom.comp_assoc,hl,hw]
  rintro z ⟨_,hz⟩
  apply loc_ext
  rw [hl]
  apply AlgHom.ext
  intro t
  obtain ⟨u,rfl⟩ := hr t
  exact DFunLike.congr_fun (show (z.comp (loc K (r s))).comp r = w.comp r by
    rw [AlgHom.comp_assoc,← restrictOpen_loc,← AlgHom.comp_assoc,hz,hw]) u

theorem certificate_shrink [Algebra.FiniteType K A] [Algebra.FiniteType K U]
    {d s : U} (hf : Certificate ((loc K d).comp f)) (hs : IsUnit (loc K s d)) :
    Certificate ((loc K s).comp f) := by
  let := loc_type K s
  let l := awayLiftAlgHom (loc K s) hs
  have hl : l.comp (loc K d) = loc K s := loc_eval _
  apply Lifts.certificate
  rw [← hl,AlgHom.comp_assoc]
  exact Lifts.comp (Lifts.ascend (by rw [hl];exact lifts_loc _ _) (lifts_loc _ _)) hf.lifts

end
end PhaseTwo.ManuscriptInterval
