import PhaseTwo.ManuscriptEarlyKoszulGood

/-! # Elimination of a nonzero coordinate in a twisted relation -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable {ε : A →ₐ[K] K} {t : Finset X.idx} {i : X.idx}

def Supported {L : Type} [Zero L] (t : Finset X.idx) (z : X.idx → L) : Prop :=
  ∀ i, i ∉ t → z i = 0

def CanLift (d : F.Data) (ε : A →ₐ[K] K) (f : Arrow R X Y) (a : D I) (t : Finset X.idx) : Prop :=
  ∀ z, Supported t z → f.eval ε z = 0 →
    ∃ (μ : F.P) (y : X.idx → A) (c : K), d.Dominant μ ∧ y ∈ good d f a μ ∧
      Supported t y ∧ c ≠ 0 ∧ ε ∘ y = c • z

def rem (y x : X.idx → A) (i : X.idx) := y i • x - x i • y

omit [Fintype I] [Algebra.FiniteType K A] in
theorem rem_supported (hy : Supported t y) (hx : Supported t x) (i : X.idx) :
    Supported (t.erase i) (rem y x i) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simp [rem,mul_comm]
  have ht : j ∉ t := fun h => hj (Finset.mem_erase.mpr ⟨he,h⟩)
  simp [rem,hx _ ht,hy _ ht]

theorem rem_second (S : Series d R) (q : d.SectionData)
    (hy : y ∈ good d f a ν) (hx : x ∈ cycles f (S.twist q μ) a) (i : X.idx) :
    x i • y ∈ good d f a (ν+S.weight (a-X.deg i)+μ) := by
  rw [show ν+S.weight (a-X.deg i)+μ = μ+S.weight (a-X.deg i)+ν by abel]
  exact good_mul (cycle_coord hx i) hy

theorem rem_good (S : Series d R) (q : d.SectionData) (hy : y ∈ good d f a ν)
    (hx : x ∈ good d f a μ) (i : X.idx) :
    rem y x i ∈ good d f a (ν+S.weight (a-X.deg i)+μ) :=
  Submodule.sub_mem _ (good_mul (cycle_coord (good_le_cycles S q hy) i) hx)
    (rem_second S q hy (good_le_cycles S q hx) i)

theorem rem_cycle (hy : y ∈ good d f a ν) (hx : x ∈ cycles f (S.twist q μ) a) (i : X.idx) :
    rem y x i ∈ cycles f (S.twist q (ν+S.weight (a-X.deg i)+μ)) a :=
  Submodule.sub_mem _ (twist_product (cycle_coord (good_le_cycles S q hy) i) hx)
    (good_le_cycles S q (rem_second S q hy hx i))

theorem CanLift.erase (S : Series d R) (q : d.SectionData) (h : CanLift d ε f a t)
    (hν : d.Dominant ν) (hy : y ∈ good d f a ν) (hs : Supported t y)
    (hi : ε (y i) ≠ 0) : CanLift d ε f a (t.erase i) := by
  intro z hz hc
  have ht : Supported t z := fun j hj => hz j (fun h => hj (Finset.mem_of_mem_erase h))
  obtain ⟨μ,x,c,hμ,hx,hx',hc',he⟩ := h z ht hc
  have hh := cycle_support (good_le_cycles S q hy) i (fun h => hi (by rw [h,map_zero]))
  refine ⟨_,rem y x i,ε (y i)*c,dominant_add
    (dominant_add hν (S.dominant (sub_nonneg.mpr hh))) hμ,rem_good S q hy hx i,
    rem_supported hs hx' _,mul_ne_zero hi hc',?_⟩
  have h₀ : ε (x i) = 0 := by
    have h := congrFun he i
    rw [Function.comp_apply,Pi.smul_apply,hz _ (Finset.notMem_erase _ _),smul_zero] at h
    exact h
  funext j
  simp only [rem,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,
    h₀,zero_mul,sub_zero]
  have h : ε (x j) = c*z j := congrFun he j
  rw [h,mul_assoc]

end
end PhaseTwo.Manuscript.Koszul
