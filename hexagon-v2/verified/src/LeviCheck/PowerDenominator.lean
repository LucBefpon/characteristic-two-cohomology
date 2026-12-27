import LeviCheck.PowerFiber

/-!
# Removing the choice of denominator

The orbit of a fixed section spans a finite-dimensional space. Clearing
finitely many translated denominators gives a nonzero stable submodule
of an induced module. Passing to its highest line replaces that common
denominator by a power of the principal minor. Stability then gives the
same result with any translate of the minor.
-/

namespace LeviCheck.Power

noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Highest CharTwo.Lattice CharTwo.Symbol Polynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {μ : F.P}
  {x y r : A} {m n q : ℕ}

/-- Degree-`m` denominators clearing all translates of `x` in degree `q`. -/
def denominators (G : AffineGroup K A) (r x : A) (q m : ℕ) : Submodule K A where
  carrier := {z | z ∈ piece G r m ∧ ∀ g, z * G.regularL g x ∈ piece G r (m+q)}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ => by rw [zero_mul]; exact Submodule.zero_mem _⟩
  add_mem' := by
    intro y z hy hz
    refine ⟨Submodule.add_mem _ hy.1 hz.1,fun g => ?_⟩
    rw [add_mul]
    exact Submodule.add_mem _ (hy.2 g) (hz.2 g)
  smul_mem' := by
    intro a z hz
    refine ⟨Submodule.smul_mem _ _ hz.1,fun g => ?_⟩
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hz.2 g)

theorem denominators_stable (G : AffineGroup K A) (r x : A) (q m : ℕ) :
    Weights.Stable G.regularL (denominators G r x q m) := by
  intro g z hz
  refine ⟨piece_stable G r m g z hz.1,fun h => ?_⟩
  have ht := piece_stable G r _ g _ (hz.2 (g⁻¹*h))
  rw [G.regularL_apply,map_mul,← G.regularL_apply,← G.regularL_apply,
    ← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at ht
  exact ht

section
variable [IsDomain A] {z : A}

/-- Finitely many translates admit a common homogeneous denominator, of a
degree allowed to grow with the number of translates. -/
theorem clear_finset (hz : z ≠ 0) (hm : z ∈ piece G r m)
    (hc : z*x ∈ piece G r (m+q)) (s : Finset A)
    (hs : (s : Set A) ⊆ Set.range fun g => G.regularL g x) :
    ∃ (k : ℕ) (w : A), w ≠ 0 ∧ w ∈ piece G r k ∧ ∀ y ∈ s, w*y ∈ piece G r (k+q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,piece_unit G r,by simp⟩
  | insert a s ha ih =>
    obtain ⟨k,w,hw,hk,hf⟩ := ih (fun _ ht => hs (Finset.mem_insert_of_mem ht))
    obtain ⟨g,rfl⟩ := hs (Finset.mem_insert_self a s)
    have hgz : G.regularL g z ≠ 0 := (map_ne_zero_iff _ (Arc.leftPull_injective g)).mpr hz
    have hgm := piece_stable G r m g z hm
    have hgc := piece_stable G r _ g _ hc
    rw [G.regularL_apply,map_mul] at hgc
    refine ⟨k+m,w*G.regularL g z,mul_ne_zero hw hgz,piece_mul hk hgm,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [mul_assoc,add_assoc]
      exact piece_mul hk hgc
    rw [mul_right_comm,add_right_comm]
    exact piece_mul (hf y hy) hgm

theorem clear_orbit (hz : z ≠ 0) (hm : z ∈ piece G r m)
    (hc : z*x ∈ piece G r (m+q)) :
    ∃ (k : ℕ) (w : A), w ≠ 0 ∧ w ∈ denominators G r x q k := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (Set.range fun g => G.regularL g x)).mp (Module.Finite.iff_fg.mp (Vertex.orbit_finite G x))
  obtain ⟨k,w,hw,hk,hf⟩ := clear_finset hz hm hc s hs
  refine ⟨k,w,hw,hk,fun g => ?_⟩
  have hg : G.regularL g x ∈ Submodule.span K (s : Set A) :=
    he ▸ (Submodule.subset_span (Set.mem_range_self (f := fun g => G.regularL g x) g))
  generalize G.regularL g x = v at hg ⊢
  induction hg using Submodule.span_induction with
  | mem y hy => exact hf y hy
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

end

variable [IsAlgClosed K]

/-- Every nonzero stable subspace of an induced module contains its highest line. -/
theorem minor_mem_of_stable (s : d.SectionData) (hr : F.Minor μ r)
    {M : Submodule K A} (hs : Weights.Stable G.regularL M) (hle : M ≤ d.inducedSpace μ)
    (hx : x ∈ M) (hx' : x ≠ 0) : r ∈ M := by
  obtain ⟨g,hg⟩ : ∃ g, G.regular x g ≠ 0 := by
    by_contra! h
    exact hx' (s.separates fun g => by rw [map_zero]; exact h g)
  let y := G.regularL g⁻¹ x
  have hy := hs g⁻¹ x hx
  have hn : G.regular y 1 ≠ 0 := by
    rw [show y = _ from rfl,G.regular_left,inv_inv,mul_one]
    exact hg
  obtain ⟨ν,hν⟩ : ∃ ν, G.regular (d.regular_split.proj ν y) 1 ≠ 0 := by
    by_contra! h
    apply hn
    rw [← d.regular_split.sum_proj y,map_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => h i
  have hproj : d.regular_split.proj ν y ∈ M :=
    d.regular_split.proj_mem (fun t _ => hs t) hy ν
  have he := d.regular_split.weight_proj ν y
  have heq : ν = μ := by
    by_contra hne
    exact hν (eig_zero_off_top (hle hproj) he hne)
  subst ν
  have hm := M.smul_mem (G.regular (d.regular_split.proj μ y) 1)⁻¹ hproj
  have ht := eig_top_minor s hr (hle hproj) he
  exact (show (G.regular (d.regular_split.proj μ y) 1)⁻¹ • d.regular_split.proj μ y = r by
    exact (congrArg ((G.regular (d.regular_split.proj μ y) 1)⁻¹ • ·) ht).trans
      (inv_smul_smul₀ hν r)) ▸ hm

variable [CharP K 2] [Algebra.FiniteType K A]

/-- Every section has a Frobenius power cleared simultaneously by the same
power of each translated minor. -/
theorem minor_denominator (red : G.Reductive) (hμ : d.Dominant μ)
    (hr : F.Minor μ r) (hx : x ∈ d.inducedSpace μ) :
    ∃ n m : ℕ, ∀ g, (G.regularL g r)^m * x^(2^n : ℕ) ∈ piece G r (m+2^n) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let s := rank.sectionData hd red
  obtain ⟨n,m,z,hz,hm,hc⟩ := rational_power red hμ hr hx
  obtain ⟨k,w,hw,hk⟩ := clear_orbit hz hm hc
  have hst := denominators_stable G r (x^(2^n : ℕ)) (2^n) k
  have hle : denominators G r (x^(2^n : ℕ)) (2^n) k ≤ d.inducedSpace (k • μ) :=
    fun _ ht => piece_induced (d := d) (hr.induced s.separates) k ht.1
  have hmin := minor_mem_of_stable s (hr.pow k) hst hle hk hw
  refine ⟨n,k,fun g => ?_⟩
  have ht := (hst g _ hmin).2 1
  rwa [map_one,one_apply_eq_self,G.regularL_apply,map_pow] at ht

end
end LeviCheck.Power
