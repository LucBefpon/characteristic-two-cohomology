import PhaseTwo.RepJetSmall

/-!
# A formal inverse theorem at rational points

Only the coordinate ring of the source variety needs to be smooth.
The target may have arbitrary relations.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank
variable {f : R →ₐ[K] S} {u : S →ₐ[K] K}


theorem jet_inverse_order (hs : InfSmooth K S) (hf : Function.Bijective (differential f u))
    (n : ℕ) :
    ∀ (D : Type) [CommRing D] [Algebra K D] (z : D →ₐ[K] K),
    (RingHom.ker z)^(n+1) = ⊥ → ∀ a : R →ₐ[K] D, z.comp a = u.comp f →
      ∃! b : S →ₐ[K] D, z.comp b = u ∧ b.comp f = a := by
  induction n with
  | zero =>
    intro D _ _ z hz a ha
    rw [pow_one] at hz
    have hi : Function.Injective z := (RingHom.injective_iff_ker_eq_bot z).mpr hz
    let b := (Algebra.ofId K D).comp u
    have hb : z.comp b = u := by
      apply AlgHom.ext
      intro s
      exact (z.commutes _).trans (Algebra.algebraMap_self_apply _)
    refine ⟨b,⟨hb,?_⟩,?_⟩
    · apply AlgHom.ext
      intro r
      apply hi
      exact (DFunLike.congr_fun hb (f r)).trans (DFunLike.congr_fun ha r).symm
    intro c hc
    apply AlgHom.ext
    intro s
    exact hi (DFunLike.congr_fun (hc.1.trans hb.symm) s)
  | succ n ih =>
    intro D _ _ z hz a ha
    let p := jet z n
    let y := residue z n
    have hp (s t : D) (hs : p s = 0) (ht : y (p t) = 0) : s * t = 0 := by
      have hm : s * t ∈ (RingHom.ker z)^(n+1+1) := by
        rw [pow_succ _ (n+1)]
        exact Ideal.mul_mem_mul ((jet_eq_zero z n s).mp hs) (show t ∈ RingHom.ker z from ht)
      rwa [hz,Ideal.mem_bot] at hm
    obtain ⟨d,⟨hd,hd'⟩,huni⟩ := ih _ y (residue_power z n) (p.comp a) ha
    obtain ⟨b,hb⟩ := hs p (jet_surj z n)
      (fun s t hs ht => hp s t hs (by rw [ht,map_zero])) d
    obtain ⟨c,hc,hc'⟩ := small_lift hf hp (show y.comp (p.comp b) = u by rw [hb,hd])
      (show p.comp a = p.comp (b.comp f) by rw [← AlgHom.comp_assoc,hb,hd'])
    have hcu : z.comp c = u := show y.comp (p.comp c) = u by rw [hc,hb,hd]
    refine ⟨c,⟨hcu,hc'⟩,fun e he => ?_⟩
    have he' : p.comp e = d := huni _ ⟨he.1,by rw [AlgHom.comp_assoc,he.2]⟩
    exact small_unique hf.1 hp he.1 (he'.trans (hc.trans hb).symm) (he.2.trans hc'.symm)

/-- Smooth source and bijective tangent map imply the local lifting property. -/
theorem jet_inverse (hs : InfSmooth K S) (hf : Function.Bijective (differential f u)) :
    JetAt f u := by
  intro D _ _ z hz
  obtain ⟨n,hn⟩ := hz
  exact jet_inverse_order hs hf n D z (by rw [pow_succ,hn,zero_mul]; rfl)

theorem polynomial_infSmooth (K ι : Type) [Field K] : InfSmooth K (MvPolynomial ι K) := by
  intro A B _ _ _ _ p hp _ b
  choose t ht using hp
  refine ⟨MvPolynomial.aeval (fun i => t (b (MvPolynomial.X i))),?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,MvPolynomial.aeval_X,ht]


end PhaseTwo.Rep
