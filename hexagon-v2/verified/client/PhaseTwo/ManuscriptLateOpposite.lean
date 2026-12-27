import PhaseTwo.ManuscriptLateForm

/-! # Theorem 12.6, pairing opposite root spaces

The upper triangular form on the torus extends by one rectangular
matrix entry for each pair of opposite root lines. The normalization
uses the actual rank-one root parameters of the flag.
-/
namespace PhaseTwo.ManuscriptLate.Metric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {x y z : G.lie}

structure Frame (d : F.Data) where
  red : G.Reductive
  full : nullSpan G = ⊤
  rank : d.RootRank
  nd : d.NoDouble
  s : Scale d
  vanishes : ∀ a, SymplecticBlocks.Quiet d a → s.c a = 0

namespace Frame
variable (M : Frame d)

def p : d.RootGroups :=
  let := M.red.domain
  M.rank.rootGroups M.nd

theorem lines : M.p.RootSpaces := by
  let := M.red.domain
  exact M.rank.spaces M.nd

def plus (i : ↥d.roots) : G.lie →ₗ[K] K :=
  (Module.Projective.exists_dual_eq_one K (M.lines.plus_nonzero i.property)).choose.comp
    (d.weightProj i.val)

def minus (i : ↥d.roots) : G.lie →ₗ[K] K :=
  (Module.Projective.exists_dual_eq_one K (M.lines.minus_nonzero i.property)).choose.comp
    (d.weightProj (-i.val))

def D : Pairing K G.lie :=
  (((M.s.toral M.red M.full).comp (d.weightProj 0)).flip.comp (d.weightProj 0)).flip +
    ∑ i : ↥d.roots, M.s.c i.val • (M.plus i).smulRight (M.minus i)

def B : Pairing K G.lie := cross M.D

theorem B_swap (x y : G.lie) : M.B x y = M.B y x := cross_swap M.D x y

theorem D_apply (x y : G.lie) :
    M.D x y = M.s.toral M.red M.full (d.weightProj 0 x) (d.weightProj 0 y) +
      ∑ i : ↥d.roots, M.s.c i.val * (M.plus i x * M.minus i y) := by
  simp only [D,LinearMap.add_apply,LinearMap.flip_apply,LinearMap.comp_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]

theorem plus_zero {i : ↥d.roots} (ha : i.val ≠ a) (hx : F.T.Weight a x) :
    M.plus i x = 0 := by
  rw [plus,LinearMap.comp_apply,d.weightProj_other ha hx,map_zero]

theorem minus_zero {i : ↥d.roots} (ha : -i.val ≠ a) (hx : F.T.Weight a x) :
    M.minus i x = 0 := by
  rw [minus,LinearMap.comp_apply,d.weightProj_other ha hx,map_zero]

theorem D_orth (hab : a+b ≠ 0) (hx : F.T.Weight a x) (hy : F.T.Weight b y) :
    M.D x y = 0 := by
  rw [M.D_apply,Finset.sum_eq_zero,add_zero]
  · by_cases ha : (0 : F.P) = a
    · rw [d.weightProj_other (show 0 ≠ b by intro e; apply hab; rw [← ha,← e,add_zero]) hy,
        map_zero]
    rw [d.weightProj_other ha hx,map_zero,LinearMap.zero_apply]
  intro i _
  by_cases ha : i.val = a
  · rw [M.minus_zero (show -i.val ≠ b by intro e; apply hab; rw [← ha,← e,add_neg_cancel]) hy,
      mul_zero,mul_zero]
  rw [M.plus_zero ha hx,zero_mul,mul_zero]

theorem B_orth (hab : a+b ≠ 0) (hx : F.T.Weight a x) (hy : F.T.Weight b y) :
    M.B x y = 0 := by
  rw [B,cross_apply,M.D_orth hab hx hy,M.D_orth (by rwa [add_comm]) hy hx,add_zero]

theorem D_torus (hx : F.T.Weight 0 x) (hy : F.T.Weight 0 y) :
    M.D x y = M.s.toral M.red M.full x y := by
  rw [M.D_apply,d.weightProj_same hx,d.weightProj_same hy,Finset.sum_eq_zero,add_zero]
  intro i _
  rw [M.plus_zero (i := i) ((d.positive _).mp i.property).1 hx,zero_mul,mul_zero]

theorem D_root (ha : a ∈ d.roots) :
    M.D (M.p.root a ha).plus.vector (M.p.root a ha).minus.vector = M.s.c a := by
  let i : ↥d.roots := ⟨a,ha⟩
  let r := M.p.root a ha
  have he : M.plus i r.plus.vector = 1 := by
    rw [plus,LinearMap.comp_apply,d.weightProj_same r.plus.vector_weight]
    exact (Module.Projective.exists_dual_eq_one K (M.lines.plus_nonzero ha)).choose_spec
  have hf : M.minus i r.minus.vector = 1 := by
    rw [minus,LinearMap.comp_apply,d.weightProj_same r.minus.vector_weight]
    exact (Module.Projective.exists_dual_eq_one K (M.lines.minus_nonzero ha)).choose_spec
  rw [M.D_apply,d.weightProj_other (Ne.symm ((d.positive _).mp ha).1) r.plus.vector_weight,
    map_zero,LinearMap.zero_apply,zero_add,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [he,hf,one_mul,mul_one]
  intro j _ hj
  rw [M.plus_zero (i := j) (fun e => hj (Subtype.ext e)) r.plus.vector_weight,
    zero_mul,mul_zero]

theorem D_neg (ha : a ∈ d.roots) (hx : F.T.Weight (-a) x) (y : G.lie) :
    M.D x y = 0 := by
  rw [M.D_apply,d.weightProj_other (Ne.symm (neg_ne_zero.mpr ((d.positive _).mp ha).1)) hx,
    map_zero,LinearMap.zero_apply,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hn : i.val ≠ -a := fun e => M.rank.support.signed.asymmetric ha (e ▸ i.property)
  rw [M.plus_zero hn hx,zero_mul,mul_zero]

theorem B_root (ha : a ∈ d.roots) :
    M.B (M.p.root a ha).plus.vector (M.p.root a ha).minus.vector = M.s.c a := by
  rw [B,cross_apply,M.D_root ha,M.D_neg ha (M.p.root a ha).minus.vector_weight
    (M.p.root a ha).plus.vector,add_zero]

theorem B_coroot (ha : a ∈ d.roots) (hz : z ∈ subgroupLie F.T.τ.range) :
    M.B (M.p.root a ha).corootTangent z = M.s.c a * F.T.dChar a z := by
  have hh := F.T.tangent_weight_zero (M.p.root a ha).coroot_mem
  have ht := F.T.tangent_weight_zero hz
  rw [B,cross_apply,M.D_torus hh ht,M.D_torus ht hh]
  exact M.s.toral_polar M.red M.full M.p ha hz

theorem D_simple (i : Node d) :
    M.D (rootAt M.p i).corootTangent (rootAt M.p i).corootTangent = M.s.c i.val := by
  have hh := F.T.tangent_weight_zero (rootAt M.p i).coroot_mem
  rw [M.D_torus hh hh]
  exact M.s.simple_value M.red M.full M.p i

end Frame
end
end PhaseTwo.ManuscriptLate.Metric
