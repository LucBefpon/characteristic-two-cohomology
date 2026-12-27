import SpinCliffordLabels

/-!
# Scalar labels from the Spin axis and the three exceptional representations
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅ cover₃ cover₄ cover₅ leftMatrix rightMatrix)
attribute [local instance] Sp.finite tensor_finiteType

def asUnit (r : R) (h : r^2 = 1) : Rˣ :=
  ⟨r,r,(sq r).symm.trans h,(sq r).symm.trans h⟩

theorem unit_square (r : R) (h : r^2 = 1) : (asUnit r h)^2 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h)

section
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {F : G.Flag} {d : F.Data} (M : Orthogonal.Vector d n alt)

def vectorAxis : Axis (projection M.red M.family) where
  point r hr := M.spinAxis (asUnit r hr)
  mul hr hs := by rw [← map_mul]; exact congrArg M.spinAxis (Units.ext rfl)
  natural u _ hr := by rw [spinAxis_extend]; exact congrArg M.spinAxis (Units.ext rfl)
  kernel := by
    intro T _ _ x
    rw [vector_kernel M]
    constructor
    · rintro ⟨u,⟨hu,rfl⟩,_⟩
      have e : u.val^2 = 1 := by rw [← Units.val_pow_eq_pow_val,hu,Units.val_one]
      exact ⟨u.val,e,congrArg M.spinAxis (Units.ext rfl)⟩
    rintro ⟨r,hr,rfl⟩
    exact ⟨_,⟨unit_square r hr,rfl⟩,fun v hv =>
      Units.ext (by rw [← M.recover v,← M.recover (asUnit r hr),hv.2])⟩
end

def spScalar (K : Type) [Field K] [Algebra K R] (n : ℕ) (r : R) (hr : r^2 = 1) :=
  (Sp.points K n R).symm (Small.scalar n r hr)

theorem spScalar_val (r : R) (hr : r^2 = 1) :
    (Sp.points K n R (spScalar K n r hr)).val = r • (1 : Sp.M n R) := by
  rw [spScalar,MulEquiv.apply_symm_apply]
  rfl

theorem spScalar_mul {r s : R} (hr : r^2 = 1) (hs : s^2 = 1) :
    spScalar K n (r*s) (square_product hr hs) = spScalar K n r hr * spScalar K n s hs := by
  apply (Sp.points K n R).injective
  apply Subtype.ext
  rw [map_mul,Sp.Mat.mul,spScalar_val,spScalar_val,spScalar_val,Matrix.smul_mul,one_mul,smul_smul]

theorem spScalar_natural (u : R →ₐ[K] S) {r : R} (hr : r^2 = 1) :
    Point.extend u (spScalar K n r hr) = spScalar K n (u r) (square_map hr u.toRingHom) := by
  apply (Sp.points K n S).injective
  apply Subtype.ext
  change (Sp.points K n R (spScalar K n r hr)).val.map u = _
  rw [spScalar_val,spScalar_val]
  ext i j
  simp [Matrix.one_apply,apply_ite u]

theorem spScalar_test (x : (Sp.group K n).Point R) {r : R} (hr : r^2 = 1) :
    spScalar K n r hr = x ↔ (Sp.points K n R x).val = r • (1 : Sp.M n R) := by
  rw [← (Sp.points K n R).injective.eq_iff,← Subtype.val_injective.eq_iff,spScalar_val,eq_comm]

variable [CharP K 2] [IsAlgClosed K]

def spAxis (n : ℕ) (b : Letter n) (V : Small.Family (Sp.group K n) n false)
    (hk : ∀ {T : Type} [CommRing T] [Algebra K T] [CharP T 2] (x : (Sp.group K n).Point T),
      V.ρ T x = 1 ↔ ∃! r : T, r^2 = 1 ∧ (Sp.points K n T x).val = r • (1 : Sp.M n T)) :
    Axis (projection (Sp.reductive K n) V) where
  point := spScalar K n
  mul := spScalar_mul
  natural := spScalar_natural
  kernel := by
    intro T _ _ x
    rcases subsingleton_or_nontrivial T with h|h
    · exact iff_of_true (trivial_point _) ⟨1,one_pow _,(trivial_point _).trans (trivial_point x).symm⟩
    let := charP_of_injective_algebraMap (algebraMap K T).injective 2
    rw [projection_kernel,hk]
    constructor
    · rintro ⟨r,⟨hr,hx⟩,_⟩
      exact ⟨r,hr,(spScalar_test _ hr).mpr hx⟩
    rintro ⟨r,hr,rfl⟩
    exact ⟨r,⟨hr,spScalar_val r hr⟩,fun s hs =>
      Small.scalar_unique b (hs.2.symm.trans (spScalar_val r hr))⟩

variable (K)
def axis_three : Axis (projection (Sp.reductive K 1) (cover₃ K)) :=
  spAxis 1 0 (cover₃ K) (Small.kernel₃ K)

def axis_five : Axis (projection (Sp.reductive K 2) (cover₅ K)) :=
  spAxis 2 0 (cover₅ K) (Small.kernel₅ K)

def scalarFour (r : R) (hr : r^2 = 1) : (spin₄ K).Point R :=
  ((prodCoordinates (spin₃ K) (spin₃ K)).points R).symm
    (spScalar K 1 r hr,spScalar K 1 r hr)

omit [CharP K 2] [IsAlgClosed K] in
theorem fst_four {r : R} (hr : r^2 = 1) :
    (fstHom (spin₃ K) (spin₃ K)).point (scalarFour K r hr) = spScalar K 1 r hr :=
  congrArg Prod.fst (((prodCoordinates (spin₃ K) (spin₃ K)).points R).apply_symm_apply
    (spScalar K 1 r hr,spScalar K 1 r hr))

omit [CharP K 2] [IsAlgClosed K] in
theorem snd_four {r : R} (hr : r^2 = 1) :
    (sndHom (spin₃ K) (spin₃ K)).point (scalarFour K r hr) = spScalar K 1 r hr :=
  congrArg Prod.snd (((prodCoordinates (spin₃ K) (spin₃ K)).points R).apply_symm_apply
    (spScalar K 1 r hr,spScalar K 1 r hr))

def axis_four : Axis (projection (redFour K) (cover₄ K)) where
  point := scalarFour K
  mul hr hs := by
    apply Product.point_ext (spin₃ K) (spin₃ K)
    · rw [map_mul,fst_four,fst_four,fst_four,spScalar_mul hr hs]
    rw [map_mul,snd_four,snd_four,snd_four,spScalar_mul hr hs]
  natural u _ hr := by
    apply Product.point_ext (spin₃ K) (spin₃ K)
    · rw [CoverCommutator.extend_point,fst_four,fst_four,spScalar_natural]
    rw [CoverCommutator.extend_point,snd_four,snd_four,spScalar_natural]
  kernel := by
    intro T _ _ x
    rcases subsingleton_or_nontrivial T with h|h
    · exact iff_of_true (trivial_point _) ⟨1,one_pow _,(trivial_point _).trans (trivial_point x).symm⟩
    let := charP_of_injective_algebraMap (algebraMap K T).injective 2
    rw [projection_kernel,Small.kernel₄]
    constructor
    · rintro ⟨r,⟨hr,hl,hh⟩,_⟩
      exact ⟨r,hr,Product.point_ext _ _ ((fst_four K hr).trans ((spScalar_test _ hr).mpr hl))
        ((snd_four K hr).trans ((spScalar_test _ hr).mpr hh))⟩
    rintro ⟨r,hr,rfl⟩
    have hl : (leftMatrix K T (scalarFour K r hr)).val = r • (1 : Sp.M 1 T) :=
      (spScalar_test _ hr).mp (fst_four K hr).symm
    have hh : (rightMatrix K T (scalarFour K r hr)).val = r • (1 : Sp.M 1 T) :=
      (spScalar_test _ hr).mp (snd_four K hr).symm
    exact ⟨r,⟨hr,hl,hh⟩,fun s hs => Small.scalar_unique 0 (hs.2.1.symm.trans hl)⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
