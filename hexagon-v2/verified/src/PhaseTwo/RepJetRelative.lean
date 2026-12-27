import PhaseTwo.RepJetFrobenius

/-!
# Formal lifting for relative Frobenius
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open _root_.PhaseTwo.Branch
open scoped TensorProduct
variable {T : Type} [CommRing T] [Algebra K T]
    {f : R →ₐ[K] S} {i : R →ₐ[K] T} {j : S →+* T} {h : T →ₐ[K] S} {u : S →ₐ[K] K}

theorem frob_approx {z : A →ₐ[K] K} (v : S →+* A)
    (hv : ∀ s, z (v s) = (u s)^2)
    {n : ℕ} (hz : (RingHom.ker z)^n = ⊥)
    {a b : S} (he : a - b ∈ (RingHom.ker u)^n) :
    v a = v b := by
  have hm : Ideal.map v (RingHom.ker u) ≤ RingHom.ker z := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change z (v x) = 0
    rw [hv,RingHom.mem_ker.mp hx,zero_pow (by decide)]
  have hle : Ideal.map v ((RingHom.ker u)^n) ≤ (RingHom.ker z)^n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hm n
  have ht := hle (Ideal.mem_map_of_mem _ he)
  rwa [hz,Ideal.mem_bot,map_sub,sub_eq_zero] at ht

theorem FrobSquare.jet [CharP K 2] (P : FrobSquare f i j h) (hf : JetAt f u) :
    JetAt h u := by
  intro D _ _ z hz a ha
  let := z.toRingHom.domain_nontrivial
  let := CharP.of_ringHom_of_ne_zero (algebraMap K D) 2 (by decide)
  have h₀ : z.comp (a.comp i) = u.comp f := by
    rw [← AlgHom.comp_assoc,ha,AlgHom.comp_assoc,show h.comp i = f from AlgHom.ext P.left]
  obtain ⟨c,⟨hc,hc'⟩,hu⟩ := hf D z hz (a.comp i) h₀
  refine ⟨c,⟨hc,?_⟩,fun d hd => hu d ⟨hd.1,?_⟩⟩
  · apply P.ext
    · intro r
      rw [AlgHom.comp_apply,P.left]
      exact DFunLike.congr_fun hc' r
    intro s
    obtain ⟨n,hn⟩ := hz
    have hn' : (RingHom.ker z)^(n+1) = ⊥ := by rw [pow_succ,hn,zero_mul]; rfl
    obtain ⟨r,hr⟩ := hf.approximate n s
    have h₁ : (c (f r))^2 = (c s)^2 :=
      frob_approx ((frobenius D 2).comp c.toRingHom)
        (fun t => (map_pow z (c t) 2).trans (congrArg (· ^ 2) (DFunLike.congr_fun hc t))) hn' hr
    have h₂ : a (j (f r)) = a (j s) :=
      frob_approx (a.toRingHom.comp j) (fun t =>
        (DFunLike.congr_fun ha (j t)).trans (by rw [AlgHom.comp_apply,P.right,map_pow])) hn' hr
    rw [AlgHom.comp_apply,P.right,map_pow,← h₁,← h₂,P.agree,map_pow]
    exact congrArg (· ^ 2) (DFunLike.congr_fun hc' r)
  rw [← hd.2,AlgHom.comp_assoc,show h.comp i = f from AlgHom.ext P.left]


end PhaseTwo.Rep
