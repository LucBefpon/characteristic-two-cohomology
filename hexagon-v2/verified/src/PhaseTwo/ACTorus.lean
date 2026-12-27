import PhaseTwo.ACEtale

/-!
# The torus map of the simply connected root datum

Over any test algebra, including nonreduced ones, the map sends coordinates
indexed by the simple roots to the product of their coroots in the original
group. Its induced map of character lattices is the restriction above.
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


variable {R U : Type} [CommRing R] [CommRing U]

def corootProduct (d : F.Data) (R : Type) [CommRing R] :
    (Node d → Rˣ) →* (Fin F.rank → Rˣ) where
  toFun z j := ∏ i : Node d, z i ^ d.coroot i.val j
  map_one' := by ext; simp
  map_mul' z w := by
    funext j
    simp only [Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

def monomials {ι : Type} [Fintype ι] (z : ι → Rˣ) :
    (ι → ℤ) →ₗ[ℤ] Additive Rˣ where
  toFun u := ∑ i, u i • Additive.ofMul (z i)
  map_add' _ _ := by simp only [Pi.add_apply,add_zsmul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

section
omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem monomials_single {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Rˣ) (i : ι) :
    monomials z (Pi.single i 1) = Additive.ofMul (z i) := by
  change ∑ j, (Pi.single i 1 : ι → ℤ) j • Additive.ofMul (z j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem free_basis {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    (f : (ι → ℤ) →+ V) (x : ι → ℤ) :
    f x = ∑ i, x i • f (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℤ) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · intro i _ hi
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hi),smul_zero]
    · exact fun hh => (hh (Finset.mem_univ _)).elim
  conv_lhs => rw [hx,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _

theorem pairing_single (j : Fin F.rank) (y : F.Y) :
    Lattice.pair (Pi.single j 1) y = y j := by
  simp only [Lattice.pair,Pi.single_apply,ite_mul,one_mul,zero_mul]
  simp

theorem corootProduct_eval (z : Node d → Rˣ) (j : Fin F.rank) :
    corootProduct d R z j =
    (monomials z (restriction d (Pi.single j 1))).toMul := by
  change (∏ i : Node d, z i ^ d.coroot i.val j) =
    (∑ i : Node d, Lattice.pair (Pi.single j 1) (d.coroot i.val) • Additive.ofMul (z i)).toMul
  rw [toMul_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [pairing_single (F := F),toMul_zsmul]; rfl

theorem corootProduct_one (z : Node d → Rˣ) :
    corootProduct d R z = 1 ↔ (restriction d).range ≤ (monomials z).ker := by
  constructor
  · intro hz x hx
    obtain ⟨u,rfl⟩ := hx
    let f := (monomials z).toAddMonoidHom.comp (restriction d).toAddMonoidHom
    change f u = 0
    rw [free_basis f]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrFun hz i
    rw [corootProduct_eval] at hi
    have he : f (Pi.single i 1) = 0 := Additive.toMul.injective hi
    rw [he,smul_zero]
  · intro hz
    funext j
    have he := LinearMap.mem_ker.mp (hz (LinearMap.mem_range_self _ (Pi.single j 1)))
    rw [corootProduct_eval,he]
    rfl

end

def scTorusMap (d : F.Data) (R : Type) [CommRing R] [Algebra K R] [Infinite K] :
    (Node d → Rˣ) →* G.Point R :=
  (F.T.splitMap.hom R).comp (corootProduct d R)

variable [Algebra K R] [Algebra K U]

omit [CharP K 2] [Algebra.FiniteType K A]

theorem scTorusMap_natural (e : R →ₐ[K] U) (z : Node d → Rˣ) :
    Point.extend e (scTorusMap d R z) =
    scTorusMap d U (fun i => Units.map e.toRingHom.toMonoidHom (z i)) := by
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap.natural,scTorusMap,MonoidHom.comp_apply]
  apply congrArg (F.T.splitMap.hom U)
  funext j
  change Units.map e.toRingHom.toMonoidHom (∏ i : Node d, z i ^ d.coroot i.val j) =
    ∏ i : Node d, Units.map e.toRingHom.toMonoidHom (z i) ^ d.coroot i.val j
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => map_zpow _ _ _

theorem scTorusMap_one (z : Node d → Rˣ) :
    scTorusMap d R z = 1 ↔ (restriction d).range ≤ (monomials z).ker := by
  rw [← corootProduct_one,scTorusMap,MonoidHom.comp_apply]
  exact map_eq_one_iff (F.T.splitMap.hom R) (F.T.splitMap_closed.1 R)

end
end CharTwo.PhaseTwo.AC
