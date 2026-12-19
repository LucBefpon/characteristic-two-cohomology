import CharTwo.VertexGradedLocal

/-!
# Independence of the graded local cohomology and its dual

The comparison is induced by a lift of the chosen isomorphism of augmented
objects. It agrees with every such lift. The computation of cycles and
boundaries in the coinduced resolution is identified with the concrete
local cohomology used in the statement of Theorem B.
-/

noncomputable section
namespace CharTwo.Canonical
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ}
    {i j p : ℤ} {n : ℕ}

structure Pieces.Iso (X Y : Pieces U) where
  forward : X.Hom Y
  reverse : Y.Hom X
  left : ∀ j x, reverse.app j (forward.app j x) = x
  right : ∀ j x, forward.app j (reverse.app j x) = x

def Pieces.refl (X : Pieces U) : X.Iso X :=
  ⟨X.ident,X.ident,fun _ _ => rfl,fun _ _ => rfl⟩

namespace Resolution

variable {A B : Resolution U} (e : (A.obj 0).Iso (B.obj 0))

def compare (n : ℕ) (j : ℤ) : A.Local n j ≃ₗ[K] B.Local n j where
  toLinearMap := (lift (A := A) (B := B) e.forward).induced n j
  invFun := (lift (A := B) (B := A) e.reverse).induced n j
  left_inv := Chain.induced_inverse _ _ e.left n j
  right_inv := Chain.induced_inverse _ _ e.right n j

theorem compare_unique (f : Chain A B) (hf : ∀ j x, (f.map 0).app j x = e.forward.app j x)
    (n : ℕ) (j : ℤ) (x : A.Local n j) : f.induced n j x = compare e n j x :=
  f.induced_unique (lift e.forward) hf n j x

theorem compare_mul (n : ℕ) (a : U.space i) (h : i+j = p) (x : A.Local n j) :
    compare e n p (A.localMul n a h x) = B.localMul n a h (compare e n j x) :=
  (lift (A := A) (B := B) e.forward).induced_mul n a h x

end Resolution

variable [CharP K 2]

namespace Internal

variable (G : Internal U)

def cochainCycles (n : ℕ) (j : ℤ) : G.resolution.cycles n j ≃ₗ[K] cycles U n j where
  toFun x := ⟨x.val.val,(mem_cycles U).mpr
    ⟨⟨x.val.property,x.property.1⟩,
      congrArg Subtype.val (G.resolution.mem_cycles.mp x.property).2⟩⟩
  invFun x := ⟨⟨x.val,x.property.1.1⟩,G.resolution.mem_cycles.mpr
    ⟨x.property.1.2,Subtype.ext ((mem_cycles U).mp x.property).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem cochainIncoming {x : (G.resolution.obj n).part j} :
    x ∈ G.resolution.incoming n j ↔ x.val ∈ incoming U n j := by
  rw [Resolution.incoming,incoming]
  split
  · rw [Submodule.mem_bot,Submodule.mem_bot]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

omit [CharP K 2] in
theorem cochainIncoming_mem {x : I K R n} (h : x ∈ incoming U n j) :
    x ∈ homogeneous U n j := by
  rw [incoming] at h
  split at h
  · rw [Submodule.mem_bot] at h
    rw [h]
    exact Submodule.zero_mem _
  exact h.1

theorem cochain_boundaries_iff (x : G.resolution.cycles n j) :
    x ∈ G.resolution.boundaries n j ↔ G.cochainCycles n j x ∈ boundaries U n j := by
  rw [Resolution.mem_boundaries,mem_boundaries]
  constructor
  · rintro ⟨y,hy,e⟩
    exact ⟨_,G.cochainIncoming.mp hy,congrArg Subtype.val e⟩
  rintro ⟨y,hy,e⟩
  exact ⟨⟨y,cochainIncoming_mem hy⟩,G.cochainIncoming.mpr hy,Subtype.ext e⟩

def cochainLocal (n : ℕ) (j : ℤ) : G.resolution.Local n j ≃ₗ[K] LocalCohomology U n j :=
  Submodule.Quotient.equiv _ _ (G.cochainCycles n j) (by
    ext y
    obtain ⟨x,rfl⟩ := (G.cochainCycles n j).surjective y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z,hz,e⟩
      exact G.cochain_boundaries_iff x |>.mp
        ((G.cochainCycles n j).injective e ▸ hz)
    intro h
    exact ⟨x,(G.cochain_boundaries_iff x).mpr h,rfl⟩)

theorem cochainLocal_cls (x : G.resolution.cycles n j) :
    G.cochainLocal n j (G.resolution.cls n j x) = cls U n j (G.cochainCycles n j x) := rfl

theorem cochainLocal_mul (n : ℕ) (a : U.space i) (h : i+j = p) (x : G.resolution.Local n j) :
    G.cochainLocal n p (G.resolution.localMul n a h x) = localMul n a h (G.cochainLocal n j x) := by
  obtain ⟨y,rfl⟩ := G.resolution.cls_surjective n j x
  rfl

end Internal

namespace Resolution

variable (A : Resolution U) (G : Internal U) (e : (A.obj 0).Iso (cochains U 0))

/-- Comparison with the local cohomology in the theorem statement. -/
def toCanonical (n : ℕ) (j : ℤ) : A.Local n j ≃ₗ[K] LocalCohomology U n j :=
  (compare (A := A) (B := G.resolution) e n j).trans (G.cochainLocal n j)

theorem toCanonical_mul (n : ℕ) (a : U.space i) (h : i+j = p) (x : A.Local n j) :
    A.toCanonical G e n p (A.localMul n a h x) = Canonical.localMul n a h (A.toCanonical G e n j x) := by
  rw [toCanonical,toCanonical,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    compare_mul,G.cochainLocal_mul]

/-- Graded dual in the opposite internal degree. -/
def omegaEquiv (D : ℕ) (p : ℤ) : Canonical.Omega U D p ≃ₗ[K] A.Omega D p :=
  (A.toCanonical G e D (-p)).dualMap

theorem omegaEquiv_mul (a : U.space i) (w : Canonical.Omega U n p) :
    A.omegaEquiv G e n (i+p) (Canonical.omegaMul a w) =
      A.omegaMul a (A.omegaEquiv G e n p w) := by
  apply LinearMap.ext
  intro x
  change w (Canonical.localMul n a (by omega : i + -(i+p) = -p)
    (A.toCanonical G e n _ x)) = w (A.toCanonical G e n _
      (A.localMul n a (by omega : i + -(i+p) = -p) x))
  rw [toCanonical_mul]

theorem generates_iff (w : Canonical.Omega U n p) :
    A.Generates (A.omegaEquiv G e n p w) ↔ Canonical.Generates w := by
  apply forall_congr'
  intro i
  rw [←(A.omegaEquiv G e n (i+p)).bijective.of_comp_iff'
    (fun a : U.space i => Canonical.omegaMul a w)]
  simp only [Function.comp_def,A.omegaEquiv_mul]

end Resolution
end CharTwo.Canonical
