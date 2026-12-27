import CharTwo.VertexGradedResolution

/-!
# Graded local cohomology in an arbitrary injective resolution

Take sections killed by powers of the irrelevant ideal, omit the
augmentation, and form cohomology in each internal degree. Multiplication
and the induced maps of cohomology are computed on homogeneous cycles.
-/

noncomputable section
namespace CharTwo.Canonical.Resolution
set_option autoImplicit false

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (A : Resolution U) {i j p : ℤ} {n : ℕ}

def incoming (n : ℕ) (j : ℤ) : Submodule K ((A.obj n).part j) :=
  if n = 0 then ⊥ else (A.obj n).supported j

theorem mem_incoming {x : (A.obj n).part j} : x ∈ A.incoming n j ↔
    x ∈ (A.obj n).supported j ∧ (n = 0 → x = 0) := by
  rw [incoming]
  split
  · next h =>
    rw [Submodule.mem_bot]
    exact ⟨fun hx => ⟨hx ▸ Submodule.zero_mem _,fun _ => hx⟩,fun hx => hx.2 h⟩
  · next h => exact ⟨fun hx => ⟨hx,fun hn => (h hn).elim⟩, And.left⟩

def cycles (n : ℕ) (j : ℤ) : Submodule K ((A.obj (n+1)).part j) :=
  (A.obj (n+1)).supported j ⊓ LinearMap.ker ((A.d (n+1)).app j)

theorem mem_cycles {x : (A.obj (n+1)).part j} : x ∈ A.cycles n j ↔
    x ∈ (A.obj (n+1)).supported j ∧ (A.d (n+1)).app j x = 0 := Iff.rfl

def boundaries (n : ℕ) (j : ℤ) : Submodule K (A.cycles n j) :=
  ((A.incoming n j).map ((A.d n).app j)).comap (A.cycles n j).subtype

theorem mem_boundaries (x : A.cycles n j) : x ∈ A.boundaries n j ↔
    ∃ y ∈ A.incoming n j, (A.d n).app j y = x.val := Iff.rfl

abbrev Local (n : ℕ) (j : ℤ) := ↥(A.cycles n j) ⧸ A.boundaries n j

def cls (n : ℕ) (j : ℤ) : A.cycles n j →ₗ[K] A.Local n j :=
  (A.boundaries n j).mkQ

theorem cls_surjective (n : ℕ) (j : ℤ) : Function.Surjective (A.cls n j) :=
  Submodule.mkQ_surjective _

theorem cls_zero_iff (x : A.cycles n j) : A.cls n j x = 0 ↔
    ∃ y ∈ A.incoming n j, (A.d n).app j y = x.val :=
  (Submodule.Quotient.mk_eq_zero _).trans (A.mem_boundaries x)

def cycleMul (n : ℕ) (a : U.space i) (e : i+j = p) :
    A.cycles n j →ₗ[K] A.cycles n p :=
  LinearMap.restrict ((A.obj (n+1)).scaleTo a e) fun x hx =>
    A.mem_cycles.mpr ⟨(A.obj _).scale_supported a e hx.1,by
      rw [Pieces.Hom.commuteTo,((A.mem_cycles).mp hx).2,map_zero]⟩

theorem incoming_smul (a : U.space i) (e : i+j = p) {x : (A.obj n).part j}
    (h : x ∈ A.incoming n j) : (A.obj n).scaleTo a e x ∈ A.incoming n p := by
  obtain ⟨hx,h0⟩ := A.mem_incoming.mp h
  exact A.mem_incoming.mpr ⟨(A.obj n).scale_supported a e hx,fun hn => by rw [h0 hn,map_zero]⟩

def localMul (n : ℕ) (a : U.space i) (e : i+j = p) :
    A.Local n j →ₗ[K] A.Local n p :=
  (A.boundaries n j).liftQ ((A.cls n p).comp (A.cycleMul n a e)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (A.mem_boundaries x).mp hx
    apply (A.cls_zero_iff _).mpr
    exact ⟨_,A.incoming_smul a e hy,by rw [Pieces.Hom.commuteTo,he];rfl⟩)

theorem localMul_cls (n : ℕ) (a : U.space i) (e : i+j = p) (x : A.cycles n j) :
    A.localMul n a e (A.cls n j x) = A.cls n p (A.cycleMul n a e x) := rfl

abbrev Omega (D : ℕ) (j : ℤ) := Module.Dual K (A.Local D (-j))

def omegaMul {D : ℕ} (a : U.space i) (w : A.Omega D p) : A.Omega D (i+p) :=
  w.comp (A.localMul D a (by omega : i + -(i+p) = -p))

def Generates {D : ℕ} (w : A.Omega D p) : Prop :=
  ∀ i : ℤ, Function.Bijective (fun a : U.space i => A.omegaMul a w)

namespace Chain

variable {A} {B C : Resolution U} (f : Chain A B)

theorem maps_incoming {x : (A.obj n).part j} (h : x ∈ A.incoming n j) :
    (f.map n).app j x ∈ B.incoming n j := by
  obtain ⟨hx,h0⟩ := A.mem_incoming.mp h
  exact B.mem_incoming.mpr ⟨(f.map n).supported hx,fun hn => by rw [h0 hn,map_zero]⟩

def onCycles (n : ℕ) (j : ℤ) : A.cycles n j →ₗ[K] B.cycles n j :=
  LinearMap.restrict ((f.map (n+1)).app j) fun x hx =>
    B.mem_cycles.mpr ⟨(f.map _).supported hx.1,by
      rw [f.commute,(A.mem_cycles.mp hx).2,map_zero]⟩

def induced (n : ℕ) (j : ℤ) : A.Local n j →ₗ[K] B.Local n j :=
  (A.boundaries n j).liftQ ((B.cls n j).comp (f.onCycles n j)) (by
    intro x hx
    obtain ⟨y,hy,he⟩ := (A.mem_boundaries x).mp hx
    apply (B.cls_zero_iff _).mpr
    exact ⟨_,f.maps_incoming hy,by rw [f.commute,he];rfl⟩)

theorem induced_cls (n : ℕ) (j : ℤ) (x : A.cycles n j) :
    f.induced n j (A.cls n j x) = B.cls n j (f.onCycles n j x) := rfl

theorem induced_mul (n : ℕ) (a : U.space i) (e : i+j = p) (x : A.Local n j) :
    f.induced n p (A.localMul n a e x) = B.localMul n a e (f.induced n j x) := by
  obtain ⟨y,rfl⟩ := A.cls_surjective n j x
  rw [localMul_cls,induced_cls,induced_cls,localMul_cls]
  exact congrArg (B.cls n p) (Subtype.ext ((f.map (n+1)).commuteTo a e y.val))

theorem induced_unique (g : Chain A B) (h : ∀ j x, (f.map 0).app j x = (g.map 0).app j x)
    (n : ℕ) (j : ℤ) (x : A.Local n j) : f.induced n j x = g.induced n j x := by
  obtain ⟨y,rfl⟩ := A.cls_surjective n j x
  obtain ⟨s,h0,hs⟩ := f.homotopy g h n
  rw [induced_cls,induced_cls,←sub_eq_zero,←map_sub,cls_zero_iff]
  exact ⟨_,B.mem_incoming.mpr ⟨s.supported y.property.1,fun h => h0 h _ _⟩,
    (hs j y.val y.property.2).symm⟩

theorem induced_comp (g : Chain B C) (n : ℕ) (j : ℤ) (x : A.Local n j) :
    (g.comp f).induced n j x = g.induced n j (f.induced n j x) := by
  obtain ⟨y,rfl⟩ := A.cls_surjective n j x
  rfl

theorem induced_ident (A : Resolution U) (n : ℕ) (j : ℤ) (x : A.Local n j) :
    A.ident.induced n j x = x := by
  obtain ⟨y,rfl⟩ := A.cls_surjective n j x
  rfl

theorem induced_inverse (g : Chain B A)
    (h : ∀ j x, (g.map 0).app j ((f.map 0).app j x) = x)
    (n : ℕ) (j : ℤ) (x : A.Local n j) : g.induced n j (f.induced n j x) = x := by
  rw [←f.induced_comp,(g.comp f).induced_unique A.ident h,induced_ident]

end Chain
end CharTwo.Canonical.Resolution
