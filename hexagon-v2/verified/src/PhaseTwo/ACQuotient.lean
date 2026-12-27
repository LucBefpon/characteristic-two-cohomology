import PhaseTwo.ACChain

/-!
# The character group of the kernel of the simply connected root datum

The simply connected semisimple torus has characters indexed by the
simple coroots. Restriction from the original torus is the vector of
pairings. The cokernel is finite and its order is odd exactly when
the simple coroot lattice is saturated at two.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


def restriction (d : F.Data) : F.P →ₗ[ℤ] (Node d → ℤ) where
  toFun x i := Lattice.pair x (d.coroot i.val)
  map_add' _ _ := funext fun _ => add_pair _ _ _
  map_smul' _ _ := funext fun _ => smul_pair _ _ _

abbrev KernelChars (d : F.Data) := (Node d → ℤ) ⧸ (restriction d).range

def cartanMatrix (d : F.Data) : Matrix (Node d) (Node d) ℤ := Matrix.of (cartan d)

omit [CharP K 2] [Algebra.FiniteType K A]

theorem det_ne_zero (hs : d.RootSupport) : (cartanMatrix d).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hv
  exact funext (cartan_nondegenerate hs (u := v) (by
    intro i _
    rw [pair_coSum]
    have hi := congrFun h i
    change ∑ j, cartan d i j * v j = 0 at hi
    exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans hi))

omit [IsAlgClosed K] in
theorem det_smul_mem (u : Node d → ℤ) :
    (cartanMatrix d).det • u ∈ (restriction d).range := by
  let M := (cartanMatrix d).transpose
  let v := M.cramer u
  refine ⟨rootSum d v,?_⟩
  have hm : M.mulVec v = (cartanMatrix d).det • u := by
    rw [show v = M.cramer u from rfl,Matrix.mulVec_cramer]
    rw [show M = (cartanMatrix d).transpose from rfl,Matrix.det_transpose]
  rw [← hm]
  funext i
  change Lattice.pair (rootSum d v) (d.coroot i.val) = ∑ j, cartan d j i * v j
  rw [rootSum,sum_pair]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_pair,mul_comm]; rfl

theorem kernelChars_finite (hs : d.RootSupport) : Finite (KernelChars d) := by
  let t := (cartanMatrix d).det
  let m := (t^2).toNat
  have hp : 0 < t^2 := sq_pos_of_ne_zero (det_ne_zero hs)
  have hm : (m:ℤ) = t^2 := Int.toNat_of_nonneg hp.le
  have : NeZero m := ⟨by omega⟩
  let f : (Node d → ZMod m) → KernelChars d := fun a =>
    Submodule.Quotient.mk (fun i => ((a i).val : ℤ))
  apply Finite.of_surjective f
  intro q
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (restriction d).range q
  let a : Node d → ZMod m := fun i => (u i : ZMod m)
  let z : Node d → ℤ := fun i => (a i).val
  have hz (i : Node d) : (m : ℤ) ∣ (z-u) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Pi.sub_apply,Int.cast_sub]
    simp only [z,Int.cast_natCast,ZMod.natCast_zmod_val,a,sub_self]
  choose v hv using hz
  have he : z - u = t • t • v := by
    funext i
    rw [hv,hm,pow_two,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  refine ⟨a,(Submodule.Quotient.eq _).mpr ?_⟩
  change z - u ∈ (restriction d).range
  rw [he]
  exact det_smul_mem _

omit [IsAlgClosed K] in
theorem OddWeights.annihilate (μ : OddWeights d) (q : KernelChars d) :
    (2*μ.r+1 : ℕ) • q = 0 := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective (restriction d).range q
  rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  refine ⟨∑ i, u i • μ.weight i,?_⟩
  funext i
  change Lattice.pair _ (d.coroot i.val) = _
  rw [μ.pair_sum,Pi.smul_apply,nsmul_eq_mul,mul_comm]

omit [IsAlgClosed K] in
theorem kernelChars_lift (h : Odd (Nat.card (KernelChars d))) : Nonempty (OddWeights d) := by
  obtain ⟨r,hr⟩ := h
  have hr' (i : Node d) : (2*r+1 : ℕ) • (Pi.single i 1 : Node d → ℤ) ∈
      (restriction d).range := by
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_smul,← hr]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
  choose μ hμ using hr'
  refine ⟨⟨r,μ,?_⟩⟩
  intro i j
  have he := congrFun (hμ i) j
  change Lattice.pair (μ i) (d.coroot j.val) = _ at he
  rw [he,Pi.smul_apply,nsmul_eq_mul,Pi.single_apply]
  split <;> simp_all only [eq_comm,mul_one,mul_zero,ite_true,ite_false]

omit [IsAlgClosed K] in
theorem odd_card_of_annihilator {Q : Type} [AddCommGroup Q] [Finite Q] {m : ℕ}
    (hm : Odd m) (ha : ∀ q : Q, m • q = 0) : Odd (Nat.card Q) := by
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card]
  by_contra hn
  have he : 2 ∣ Fintype.card Q := by rw [Nat.odd_iff] at hn; omega
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 he
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ha x)
  rw [hx] at h
  rw [Nat.odd_iff] at hm
  omega

theorem kernelChars_odd_iff (hs : d.RootSupport) :
    Odd (Nat.card (KernelChars d)) ↔ SimpleSaturated d := by
  rw [← oddWeights_iff_saturated]
  have := kernelChars_finite hs
  exact ⟨kernelChars_lift,fun ⟨μ⟩ => odd_card_of_annihilator ⟨μ.r,rfl⟩ μ.annihilate⟩

theorem independent_iff_typeAC_odd (hs : d.RootSupport) (hd : d.NoDouble)
    (hex : d.Expansion) (w : d.Representative) :
    LinearIndependent (ZMod 2) (fun b : d.cascade => OrbitLattice.reduce (d.coroot b.val)) ↔
      TypeAC d ∧ Odd (Nat.card (KernelChars d)) := by
  rw [independent_iff_rowBound_saturated hs hd hex w,rowBound_iff_typeAC hs,kernelChars_odd_iff hs]

end
end CharTwo.PhaseTwo.AC
