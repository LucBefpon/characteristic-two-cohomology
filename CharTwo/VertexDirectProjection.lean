import CharTwo.VertexDirectGrading
import CharTwo.VertexGradedCoind

/-!
# Projection of the full coinduced resolution to a fixed degree

Coinduced terms may contain vectors with infinitely many components.
A single projection is nevertheless defined on the entire term, by
testing each possible degree of the input. These projections commute
with the differential and preserve every bound on torsion.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (L : Internal U) {m n : ℕ} {i j : ℤ}

private def levelValue (P : ℤ → Module.End K (I K R n)) (j : ℤ) (x : I K R (n+1)) :
    I K R (n+1) :=
  Bar.Coind.ofLin (L.assemble fun i =>
    (P (j+i)).comp ((atArg K R n x).comp (U.space i).subtype))

private theorem level_at (P : ℤ → Module.End K (I K R n)) (j : ℤ)
    (x : I K R (n+1)) (a : U.space i) :
    atArg K R n (levelValue L P j x) a.val = P (j+i) (atArg K R n x a.val) :=
  L.assemble_apply (fun i => (P (j+i)).comp ((atArg K R n x).comp (U.space i).subtype)) a

private def level (P : ℤ → Module.End K (I K R n)) (j : ℤ) : Module.End K (I K R (n+1)) where
  toFun := levelValue L P j
  map_add' x y := by
    apply L.coind_ext
    intro i a
    rw [at_add,level_at,level_at,level_at,at_add,map_add]
  map_smul' c x := by
    apply L.coind_ext
    intro i a
    rw [RingHom.id_apply,at_scalar,level_at,level_at,at_scalar,map_smul]

def project : (n : ℕ) → ℤ → Module.End K (I K R n)
  | 0, j => (U.space j).subtype.comp (L.projection j)
  | n+1, j => level L (project n) j

theorem project_zero (j : ℤ) (x : R) : project L 0 j x = L.proj j x := rfl

theorem project_at (j : ℤ) (x : I K R (n+1)) (a : U.space i) :
    atArg K R n (project L (n+1) j x) a.val =
      project L n (j+i) (atArg K R n x a.val) :=
  level_at L (project L n) j x a

theorem project_mem (j : ℤ) (x : I K R n) : project L n j x ∈ homogeneous U n j := by
  induction n generalizing j with
  | zero => exact L.homogeneous j x
  | succ n ih =>
    intro i a ha
    rw [project_at L j x (⟨a,ha⟩ : U.space i)]
    exact ih _ _

theorem project_pure {x : I K R n} (hx : x ∈ homogeneous U n i) (j : ℤ) :
    project L n j x = if j = i then x else 0 := by
  induction n generalizing i j with
  | zero => exact L.on_pure hx j
  | succ n ih =>
    apply L.coind_ext
    intro l a
    rw [project_at,ih ((homogeneous_succ U).mp hx l _ a.property)]
    simp only [add_left_inj]
    split <;> rfl

theorem project_fixed {x : I K R n} (hx : x ∈ homogeneous U n j) : project L n j x = x :=
  (project_pure L hx j).trans (ite_eq_left rfl)

theorem project_smul {a : R} (ha : a ∈ U.space i) (j : ℤ) (x : I K R n) :
    project L n (i+j) (a • x) = a • project L n j x := by
  cases n with
  | zero =>
    let y : R := x
    change L.proj (i+j) (a*y) = a * L.proj j y
    rw [L.times ha,add_sub_cancel_left]
  | succ n =>
    apply L.coind_ext
    intro l b
    rw [at_smul,project_at L j x (⟨b.val*a,U.mul b.property ha⟩ : U.space (l+i)),
      project_at,at_smul,show i+j+l = j+(l+i) by omega]

theorem project_d (j : ℤ) (x : I K R n) :
    project L (n+1) j (differential K R n x) = differential K R n (project L n j x) := by
  induction n generalizing j with
  | zero =>
    apply L.coind_ext
    intro i a
    rw [project_at,add_comm j]
    exact project_smul L a.property j x
  | succ n ih =>
    apply L.coind_ext
    intro i a
    rw [project_at,step,step,map_add,ih,project_at,add_comm j,
      project_smul L a.property j x]

theorem project_killed {x : I K R n} (hx : ∀ a ∈ (irrelevant U)^m, a • x = 0) (j : ℤ) :
    ∀ a ∈ (irrelevant U)^m, a • project L n j x = 0 := by
  change (cochains U n).Killed m (project L n j x)
  change (cochains U n).Killed m x at hx
  induction m generalizing j x with
  | zero =>
    rw [Pieces.killed_zero] at hx ⊢
    rw [hx,map_zero]
  | succ m ih =>
    rw [Pieces.killed_succ] at hx ⊢
    intro i hi a ha
    rw [← project_smul L ha]
    exact ih _ (hx i hi a ha)

end
end CharTwo.Canonical.Direct
