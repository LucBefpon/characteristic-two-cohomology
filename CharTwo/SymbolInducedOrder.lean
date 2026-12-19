import CharTwo.SymbolContractedOrder
import CharTwo.SymbolVertexSupport

/-!
# A finite jet bound on the ordinary induced representation

On each torus weight the order at the identity is at most the difference
between the inducing height and the weight height. Applying the longest
representative bounds that difference by twice the inducing height.
The resulting injection into a finite jet algebra proves finiteness of
the induced representation, including for arbitrary inducing characters.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j : F.P} {x : A} (B : BigCell d.weights)

/-- The longest element reverses the cocharacter defining height. -/
def Reverses (d : F.Data) : Prop := ∀ j, d.height (d.w₀ j) = -d.height j

include B in
theorem inducedSpace_nonzero (hx : x ∈ d.inducedSpace i) (hn : x ≠ 0) :
    ∃ u ∈ F.U, G.regular x u ≠ 0 := by
  by_contra! hz
  apply hn
  apply B.opposite_dense
  intro u hu t ht v hv
  rw [(d.mem_inducedSpace.mp hx).2.1 _ v hv,(d.mem_inducedSpace.mp hx).2.2 _ t ht,
    hz _ (unipotents_inv hu),mul_zero]

include B in
theorem inducedSpace_eig_order (h : d.ContractsBoth) (hx : x ∈ d.inducedSpace i)
    (he : x ∈ d.weights.eig G.regularL j) (hn : x ≠ 0) {n : ℕ} (ho : x ∈ G.m^n) :
    (n : ℤ) ≤ d.height i - d.height j := by
  obtain ⟨u,hu,hu'⟩ := inducedSpace_nonzero B hx hn
  exact d.inducedSpace_order hx he (h.upper _ hu) hu' ho

include B in
theorem inducedSpace_height (h : d.ContractsBoth) (hx : x ∈ d.inducedSpace i)
    (he : x ∈ d.weights.eig G.regularL j) (hn : x ≠ 0) : d.height j ≤ d.height i := by
  have := inducedSpace_eig_order B h hx he hn (n := 0) (by rw [pow_zero,Ideal.one_eq_top]; trivial)
  omega

theorem Representative.weight (w : d.Representative) (he : x ∈ d.weights.eig G.regularL j) :
    G.regularL w.n x ∈ d.weights.eig G.regularL (d.w₀ j) := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,heq⟩ := w.acts t
  have hm : F.T.τ t * w.n = w.n * F.T.τ u := by
    rw [← hu,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  change _ = F.T.χ (d.w₀ j) (F.T.τ t) • _
  rw [← mul_apply_eq_comp,← map_mul,hm,map_mul,mul_apply_eq_comp,
    (d.weights.mem_eig _).mp he _ ⟨u,rfl⟩,map_smul,F.T.χ_apply,heq]
  rw [show d.weights.χ j (F.T.τ u) = (character j u : K) from F.T.χ_apply j u]

include B in
theorem inducedSpace_jet (h : d.ContractsBoth) (w : d.Representative) (hr : d.Reverses)
    (hx : x ∈ d.inducedSpace i) (he : x ∈ d.weights.eig G.regularL j) (hn : x ≠ 0)
    {n : ℕ} (ho : x ∈ G.m^n) : (n : ℤ) ≤ 2*d.height i := by
  have hw := d.inducedSpace_stable i w.n _ hx
  have hw' : G.regularL w.n x ≠ 0 := by
    intro hz
    have hh := congrArg (G.regularL w.n⁻¹) hz
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at hh
    exact hn hh
  have h₁ := inducedSpace_height B h hw (w.weight he) hw'
  rw [hr] at h₁
  have h₂ := inducedSpace_eig_order B h hx he hn ho
  omega

include B in
theorem inducedSpace_order_stable {n : ℕ} {t : G.Point K} (ht : t ∈ d.weights.torus)
    (hx : x ∈ d.inducedSpace i) (ho : x ∈ G.m^n) : G.regularL t x ∈ G.m^n := by
  have he : G.regularL t x = d.weights.χ i t • G.diagonal t x := by
    apply B.regular_injective
    funext g
    rw [G.regular_left,G.diagonal_biaction,map_smul,Pi.smul_apply,smul_eq_mul,G.biaction_regular]
    have ha := (d.mem_inducedSpace.mp hx).2.2 (t⁻¹*g*t) t ht
    rwa [mul_inv_cancel_right] at ha
  rw [he]
  have ha : G.diagonal t x ∈ G.m^n :=
    map_pow_mem (m := G.m) (n := G.m) (conjugate t).pull.toRingHom (fun _ hm => (conjugate t).m_le hm) ho
  exact ((G.m^n).restrictScalars K).smul_mem _ ha

include B in
theorem inducedSpace_zero (h : d.ContractsBoth) (w : d.Representative) (hr : d.Reverses)
    (hx : x ∈ d.inducedSpace i) {n : ℕ} (hn : 2*d.height i < n) (ho : x ∈ G.m^n) : x = 0 := by
  let S := d.inducedSpace i ⊓ (G.m^n).restrictScalars K
  have hs : ∀ t ∈ d.weights.torus, ∀ y ∈ S, G.regularL t y ∈ S :=
    fun t ht _ hy => ⟨d.inducedSpace_stable i t _ hy.1,inducedSpace_order_stable B ht hy.1 hy.2⟩
  apply d.regular_split.zero_of_proj
  intro j
  have hj := d.regular_split.proj_mem hs (show x ∈ S from ⟨hx,ho⟩) j
  by_contra hz
  exact hn.not_ge (inducedSpace_jet B h w hr hj.1 (d.regular_split.weight_proj _ _) hz hj.2)

include B in
theorem inducedSpace_finite [Algebra.FiniteType K A] (h : d.ContractsBoth)
    (w : d.Representative) (hr : d.Reverses) (i : F.P) :
    Module.Finite K (d.inducedSpace i) := by
  let n := (2*d.height i).toNat + 1
  have hn : 2*d.height i < n := by unfold n; omega
  let := finite_at_point G.ε (G.m^n) (fun x hx => ⟨n,Ideal.pow_mem_pow hx n⟩)
  let f := (Ideal.Quotient.mkₐ K (G.m^n)).toLinearMap.domRestrict (d.inducedSpace i)
  apply Module.Finite.of_injective f
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  exact inducedSpace_zero B h w hr x.property hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)

include B in
theorem induced_finite [Algebra.FiniteType K A] (h : d.ContractsBoth)
    (w : d.Representative) (hr : d.Reverses) (i : F.P) :
    Module.Finite K (G.Induced d.weights i) := by
  let := inducedSpace_finite B h w hr i
  let f := (G.regular.toLinearMap.domRestrict (d.inducedSpace i)).codRestrict
    (G.Induced d.weights i) (fun x => x.property)
  apply Module.Finite.of_surjective f
  rintro ⟨y,hy⟩
  obtain ⟨a,ha⟩ := hy.1
  exact ⟨⟨a,d.mem_inducedSpace.mpr (ha.symm ▸ hy)⟩,Subtype.ext ha⟩

end
end CharTwo.AffineGroup.Flag.Data
