import PhaseTwo.ManuscriptOrbitTracePartition

/-!
# The trace form on the simple coroot span

The sum of the forms of the isolated chains sends each simple coroot
to the corresponding simple root. Their independence in characteristic
two therefore detects every vector in the simple coroot span.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Trace

open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open CharTwo.ExtensionA204.IntegrationDischarge
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

variable {m : ℤ} {i : Node d} {S : Finset F.P} {T : Finset (Finset F.P)}
    {r : ℕ}

def value (b : CharTwo.Lattice r) (x : Fin r → K) := ∑ k, (b k : K) * x k

def form (T : Finset (Finset (CharTwo.Lattice r))) (y : Fin r → K) :
    (Fin r → K) →ₗ[K] K where
  toFun x := ∑ S ∈ T, ∑ b ∈ S, value b x * value b y
  map_add' x z := by
    simp only [value,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_mul]
  map_smul' c x := by
    simp only [smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun b _ => ?_
    have hv : value b (c • x) = c * value b x := by
      rw [value,value,Finset.mul_sum]
      simp only [Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hv,mul_assoc]

section
omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem value_pair (b : F.P) (i : Node d) :
    value b (fun j => (d.coroot i.val j : K)) = (test b i : K) := by
  simp only [value,test,Lattice.pair,Int.cast_sum,Int.cast_mul]

theorem value_step (b a : CharTwo.Lattice r) (m : ℤ) (x : Fin r → K) :
    value (b - m • a) x = value b x - (m : K) * value a x := by
  simp only [value,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,
    sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem value_at (b : CharTwo.Lattice r) (j : Fin r) :
    value b (Pi.single j (1 : K)) = (b j : K) := by
  simp [value,Pi.single_apply]

theorem Edge.reflected (h : Edge m S i) (b : F.P) (hb : b ∈ S) :
    d.rootReflection i.val b ∈ S := by
  obtain ⟨u,hu,v,hv,_,he,hu',hv',hz⟩ := h
  change b - test b i • i.val ∈ S
  by_cases h : b = u
  · rw [h,hu',← he]
    exact hv
  by_cases h' : b = v
  · rw [h',hv',neg_smul,sub_neg_eq_add,he,sub_add_cancel]
    exact hu
  rw [hz b hb h h',zero_smul,sub_zero]
  exact hb

theorem Edge.trace (h : Edge m S i) (hm : (m : K) = 1) (y : Fin F.rank → K) :
    ∑ b ∈ S, value b (fun j => (d.coroot i.val j : K)) * value b y = value i.val y := by
  obtain ⟨u,hu,v,hv,hne,he,hu',hv',hz⟩ := h
  have hv₁ := Finset.mem_erase.mpr ⟨Ne.symm hne,hv⟩
  rw [← Finset.add_sum_erase S _ hu,← Finset.add_sum_erase _ _ hv₁,
    Finset.sum_eq_zero,add_zero]
  · rw [value_pair,value_pair,hu',hv',Int.cast_neg,he,value_step,hm]
    ring
  intro b hb
  obtain ⟨h₁,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨h₂,hb⟩ := Finset.mem_erase.mp hb
  rw [value_pair,hz b hb h₂ h₁,Int.cast_zero,zero_mul]

theorem Family.stable (h : Family m Finset.univ T (d := d)) (S) (hs : S ∈ T) :
    ∀ a ∈ simpleRoots d.roots, ∀ b ∈ S, d.rootReflection a b ∈ S := by
  intro a ha b hb
  let i : Node d := ⟨a,ha⟩
  obtain ⟨U,hU,he,hz⟩ := h.1 i (Finset.mem_univ _)
  by_cases h : S = U
  · subst S
    exact he.reflected b hb
  change b - test b i • i.val ∈ S
  rwa [hz S hs h b hb,zero_smul,sub_zero]

theorem Family.coroot (h : Family m Finset.univ T (d := d)) (hm : (m : K) = 1)
    (y : Fin F.rank → K) (i : Node d) :
    form T y (fun j => (d.coroot i.val j : K)) = value i.val y := by
  obtain ⟨U,hU,he,hz⟩ := h.1 i (Finset.mem_univ _)
  change ∑ S ∈ T, ∑ b ∈ S, value b (fun j => (d.coroot i.val j : K)) * value b y = _
  rw [Finset.sum_eq_single_of_mem U hU]
  · exact he.trace hm y
  intro S hS hn
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [value_pair,hz S hS hn b hb,Int.cast_zero,zero_mul]

theorem radical (h : Family m Finset.univ T (d := d)) (hm : (m : K) = 1)
    (hi : LinearIndependent K (fun i : Node d => fun j => (i.val j : K)))
    (x : Fin F.rank → K) (hx : ∀ y, form T y x = 0)
    (hc : x ∈ Submodule.span K (Set.range (fun a : Node d => fun i => (d.coroot a.val i : K)))) :
    x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hc
  have he : ∑ a : Node d, c a • (fun j => (a.val j : K)) = 0 := by
    funext j
    have hg := hx (Pi.single j 1)
    rw [map_sum] at hg
    simp only [map_smul,h.coroot hm,value_at] at hg
    rw [Finset.sum_apply]
    exact hg
  have hz := Fintype.linearIndependent_iff.mp hi c he
  exact Finset.sum_eq_zero fun i _ => by rw [hz i,zero_smul]

end

theorem packets (red : G.Reductive) (d : F.Data) (hf : d.f = 0) :
    ∃ T : Finset (Finset F.P),
      (∀ S ∈ T, ∀ a ∈ simpleRoots d.roots, ∀ b ∈ S, d.rootReflection a b ∈ S) ∧
      ∀ x : Fin F.rank → K, (∀ y : Fin F.rank → K,
        ∑ S ∈ T, ∑ b ∈ S, (∑ i, (b i : K)*x i) * (∑ i, (b i : K)*y i) = 0) →
        x ∈ Submodule.span K (Set.range (fun a : ↥(simpleRoots d.roots) =>
          fun i => (d.coroot a.val i : K))) → x = 0 := by
  obtain ⟨hs,hd,e,⟨w⟩⟩ := reductive_root_hypotheses d red
  have hr := defect_zero_rootType red hf
  obtain ⟨hrow,hc⟩ := (independent_iff_rowBound_saturated hs hd e w).mp hr.coroot_indep
  obtain ⟨μ⟩ := oddWeights_iff_saturated.mpr hc
  obtain ⟨T,hT⟩ := family hs μ hrow (single_edges hs hd e w hf hrow hr)
    Finset.univ (fun _ _ _ h _ => h)
  have hm : (sizeOfStep μ : K) = 1 := by
    unfold sizeOfStep
    push_cast
    rw [CharTwo.two_eq_zero,zero_mul,zero_add]
  exact ⟨T,hT.stable,radical hT hm (independent_roots hs hd e w.involutive hf)⟩

end PhaseTwo.ManuscriptOrbit.Trace
