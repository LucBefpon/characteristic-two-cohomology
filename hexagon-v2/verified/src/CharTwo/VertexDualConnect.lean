import CharTwo.VertexDualStage

/-!
# The connecting map onto the next top group

Surjectivity uses vanishing above the former top degree. Exactness
of the image of a representative is equivalent to membership in the
ideal with the added parameter power. All comparisons occur inside
the homogeneous power-annihilated complexes.
-/

noncomputable section
namespace CharTwo.Vertex.Duality.Model

open Canonical Free Regular
set_option autoImplicit false

variable {σ B K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {S : Finset σ} {m n : ℕ} {i : σ} {j k : ℤ} {x a : R}
    [Fintype σ] {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (M : Model U r S d n)
    (P : Presentation K (Degree U) d w r g) (G : Grading (algebraMap K R) (Degree U))

def preimage (i : σ) (m : ℕ) : R →ₗ[K] Term K R n := (lift P i m n).comp (M.rep m)

def connect (i : σ) (m : ℕ) : R →ₗ[K] Term K R (n+1) :=
  ((δ K R n).restrictScalars K).comp (M.preimage P i m)

theorem smul_preimage (i : σ) (m : ℕ) (x : R) :
    r i ^ m • M.preimage P i m x = M.rep m x := smul_lift P i m n _

theorem connect_apply (i : σ) (m : ℕ) (x : R) :
    M.connect P i m x = δ K R n (M.preimage P i m x) := rfl

theorem adjusted (hx : x ∈ U.space (j+shift d m (n+1))) :
    x ∈ U.space (amount d m+j+shift d m n) := by
  rwa [shift_add,show j+(amount d m + shift d m n) = amount d m+j+shift d m n by omega] at hx

include G in
theorem preimage_mem (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1))) :
    M.preimage P i m x ∈ stage U r S m n j :=
  lift_mem P G hi (M.cycle (adjusted hx)).1 (by omega)

variable [DecidableEq σ] [CharP K 2]

include G in
theorem connect_cycle (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1))) :
    M.connect P i m x ∈ closed U r (insert i S) m (n+1) j := by
  rw [M.connect_apply]
  refine mem_closed.mpr ⟨stage_insert.mpr ⟨stage_d (M.preimage_mem P G hi hx),?_⟩,
    square K R _ _⟩
  rw [← map_smul,M.smul_preimage]
  exact (mem_closed.mp (M.cycle (adjusted hx))).2

include G in
theorem connect_onto (hi : i ∉ S) {z : Term K R (n+1)}
    (hz : z ∈ closed U r (insert i S) m (n+1) j) :
    ∃ x ∈ U.space (j+shift d m (n+1)),
      z - M.connect P i m x ∈ boundary U r (insert i S) m (n+1) j := by
  obtain ⟨hs,ha⟩ := stage_insert.mp hz.1
  have hb := M.above (Nat.lt_succ_self _) (mem_closed.mpr ⟨hs,(mem_closed.mp hz).2⟩)
  obtain ⟨y,hy,he⟩ := mem_boundary.mp hb
  have hm : r i^m • y ∈ closed U r S m n (amount d m+j) :=
    mem_closed.mpr ⟨stage_smul (power_degree P G i m) hy rfl,by rw [map_smul,he,ha]⟩
  obtain ⟨x,hx,hb⟩ := M.onto hm
  have hx' : x ∈ U.space (j+shift d m (n+1)) := by
    rwa [shift_add,show j+(amount d m + shift d m n) = amount d m+j+shift d m n by omega]
  refine ⟨x,hx',?_⟩
  rw [← he,M.connect_apply]
  exact Duality.compare P G hi hy (M.preimage_mem P G hi hx')
    (by rw [M.smul_preimage];exact hb)

include G in
theorem connect_multiply (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1)))
    (ha : a ∈ U.space k) :
    a • M.connect P i m x - M.connect P i m (a*x) ∈
      boundary U r (insert i S) m (n+1) (k+j) := by
  have hm : a*x ∈ U.space (k+j+shift d m (n+1)) := by
    rw [add_assoc];exact U.mul ha hx
  rw [M.connect_apply,M.connect_apply,← map_smul]
  apply Duality.compare P G hi (stage_smul ha (M.preimage_mem P G hi hx) rfl)
    (M.preimage_mem P G hi hm)
  rw [smul_comm,M.smul_preimage,M.smul_preimage,
    show amount d m + (k+j) = k + (amount d m + j) by omega]
  exact M.multiply (adjusted hx) ha

include G in
theorem connect_kernel (hi : i ∉ S) (hx : x ∈ U.space (j+shift d m (n+1))) :
    M.connect P i m x ∈ boundary U r (insert i S) m (n+1) j ↔
      x ∈ powerIdeal r (insert i S) m := by
  have hp := M.preimage_mem P G hi hx
  have hr := power_degree P G i m
  have hmul {a : R} (ha : a ∈ U.space (j+shift d m n)) :
      x - r i^m*a ∈ U.space (amount d m+j+shift d m n) := by
    apply Submodule.sub_mem _ (adjusted hx)
    rw [add_assoc]
    exact U.mul hr ha
  rw [M.connect_apply]
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_boundary.mp h
    obtain ⟨hy,hz⟩ := stage_insert.mp hy
    have hc : M.preimage P i m x - y ∈ closed U r S m n j :=
      mem_closed.mpr ⟨Submodule.sub_mem _ hp hy,by rw [map_sub,he,sub_self]⟩
    obtain ⟨a,ha,hb⟩ := M.onto hc
    have h := boundary_smul hr hb rfl
    rw [smul_sub,smul_sub,M.smul_preimage,hz,sub_zero] at h
    have h' := (boundary U r S m n (amount d m+j)).add_mem h (M.multiply ha hr)
    rw [sub_add_sub_cancel,← map_sub] at h'
    exact power_insert.mpr ⟨a,(M.kernel (hmul ha)).mp h'⟩
  intro h
  obtain ⟨a,ha,hb⟩ := power_homogeneous G P.parameter h hx
  rw [shift_add,show j+(amount d m+shift d m n)-amount d m = j+shift d m n by omega] at ha
  have ht := (M.kernel (hmul ha)).mpr hb
  rw [map_sub] at ht
  have hd := (boundary U r S m n (amount d m+j)).sub_mem ht (M.multiply ha hr)
  rw [sub_sub_sub_cancel_right] at hd
  have hc := M.cycle ha
  have hh := Duality.compare P G hi hp hc.1 (by rw [M.smul_preimage];exact hd)
  rwa [(mem_closed.mp hc).2,sub_zero] at hh

end CharTwo.Vertex.Duality.Model
