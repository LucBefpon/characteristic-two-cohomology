import CharTwo.VertexDirectMaps

/-!
# Internal degrees of Ext from the powers of the irrelevant ideal

The resolution is augmented. Hence its slot n+1 computes Ext in
cohomological degree n, and slot zero must be omitted from the
boundaries. All Hom differentials are actual postcomposition.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (U : IndexedAlgebra K R ℤ)

def Z (m n : ℕ) (j : ℤ) : Submodule K (Maps U m (n+1)) :=
  maps U m (n+1) j ⊓ (d U m (n+1)).ker

def previous (m n : ℕ) (j : ℤ) : Submodule K (Maps U m n) :=
  if n = 0 then ⊥ else maps U m n j

theorem previous_zero (m : ℕ) (j : ℤ) : previous U m 0 j = ⊥ := by rw [previous,ite_eq_left rfl]

theorem previous_succ (m n : ℕ) (j : ℤ) : previous U m (n+1) j = maps U m (n+1) j := by
  rw [previous,ite_eq_right (Nat.succ_ne_zero _)]

def B (m n : ℕ) (j : ℤ) : Submodule K (Z U m n j) :=
  ((previous U m n j).map (d U m n)).comap (Z U m n j).subtype

/-- Ext in degree n, computed by maps of internal degree j from the quotient. -/
abbrev Piece (m n : ℕ) (j : ℤ) := ↥(Z U m n j) ⧸ B U m n j

def ofCycle (m n : ℕ) (j : ℤ) : Z U m n j →ₗ[K] Piece U m n j := (B U m n j).mkQ

theorem ofCycle_surjective (m n : ℕ) (j : ℤ) : Function.Surjective (ofCycle U m n j) :=
  Submodule.mkQ_surjective _

variable {U} {m n : ℕ} {j : ℤ}

theorem mem_Z (z : Maps U m (n+1)) :
    z ∈ Z U m n j ↔ z 1 ∈ homogeneous U (n+1) j ∧ differential K R (n+1) (z 1) = 0 := by
  refine ⟨fun h => ⟨(mem_maps _).mp h.1,LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) 1⟩,?_⟩
  exact fun h => ⟨(mem_maps _).mpr h.1,LinearMap.mem_ker.mpr (maps_ext h.2)⟩

theorem mem_previous (z : Maps U m n) :
    z ∈ previous U m n j ↔ z 1 ∈ homogeneous U n j ∧ (n = 0 → z 1 = 0) := by
  by_cases hn : n = 0
  · rw [previous,ite_eq_left hn,Submodule.mem_bot]
    exact ⟨by rintro rfl; exact ⟨Submodule.zero_mem _,fun _ => rfl⟩,
      fun h => maps_ext (h.2 hn)⟩
  rw [previous,ite_eq_right hn,mem_maps]
  exact ⟨fun h => ⟨h,fun e => False.elim (hn e)⟩,And.left⟩

theorem mem_B (x : Z U m n j) : x ∈ B U m n j ↔
    ∃ y ∈ previous U m n j, d U m n y = x.val := Iff.rfl

theorem d_previous [CharP K 2] {y : Maps U m n} (hy : y ∈ previous U m n j) :
    d U m n y ∈ Z U m n j :=
  ⟨d_mem ((mem_maps _).mpr ((mem_previous _).mp hy).1),LinearMap.mem_ker.mpr (d_d y)⟩

theorem ofCycle_zero (x : Z U m n j) :
    ofCycle U m n j x = 0 ↔ ∃ y ∈ previous U m n j, d U m n y = x.val :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_B x)

theorem B_zero (U : IndexedAlgebra K R ℤ) (m : ℕ) (j : ℤ) : B U m 0 j = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y,hy,he⟩ := (mem_B x).mp hx
  rw [previous_zero,Submodule.mem_bot] at hy
  rw [hy,map_zero] at he
  rw [Submodule.mem_bot]
  exact Subtype.ext he.symm

theorem ofCycle_degree_zero_iff (x : Z U m 0 j) :
    ofCycle U m 0 j x = 0 ↔ x = 0 := by
  change Submodule.Quotient.mk x = (0 : Piece U m 0 j) ↔ _
  rw [Submodule.Quotient.mk_eq_zero,B_zero,Submodule.mem_bot]

end
end CharTwo.Canonical.Direct
