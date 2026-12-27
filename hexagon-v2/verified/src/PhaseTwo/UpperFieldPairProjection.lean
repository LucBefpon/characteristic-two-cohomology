import PhaseTwo.UpperFieldPairNormal

/-! # The scheme projection onto the torus factor -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
open Algebra.TensorProduct
variable {S : Type} [CommRing S] [Algebra K S]
    {L : Type} [Field L] [Algebra K L]
    {E : Subgroup ((G.extendField L).Point L)}
    (p : Decomposes (f.scalarExtension L) (v.scalarExtension L) E)

theorem Decomposes.torus_mul (hn : Normalizes f v) (x y : p.subgroup.scheme.Point S) :
    p.torus (x*y) = p.torus x * p.torus y := by
  obtain ⟨w,hw⟩ := hn S (p.torus y)⁻¹ (p.radical x)
  rw [map_inv,inv_inv] at hw
  apply p.torus_eq _ (u := w * p.radical y)
  rw [map_mul,map_mul,map_mul,hw,← p.formula x,← p.formula y]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem Decomposes.torus_natural {R : Type} [CommRing R] [Algebra K R]
    (q : S →ₐ[K] R) (x : p.subgroup.scheme.Point S) :
    p.torus (Point.extend q x) = Point.extend q (p.torus x) := by
  apply p.torus_eq _ (u := Point.extend q (p.radical x))
  have h := congrArg (Point.extend q) (p.formula x)
  rw [map_mul] at h
  exact h

theorem Decomposes.torus_generic (x : p.subgroup.scheme.Point S) :
    (⟨x.eval.comp (p.torus p.subgroup.scheme.generic).eval⟩ : D.Point S) = p.torus x :=
  (p.torus_natural x.eval p.subgroup.scheme.generic).symm

def Decomposes.projection (hn : Normalizes f v) : p.subgroup.scheme.Hom D where
  pull := (p.torus p.subgroup.scheme.generic).eval
  product := by
    intro S _ _ x y
    rw [p.torus_generic,p.torus_generic,p.torus_generic,p.torus_mul hn]

theorem Decomposes.projection_point (hn : Normalizes f v) (x : p.subgroup.scheme.Point S) :
    (p.projection hn).point x = p.torus x := p.torus_generic x

theorem Decomposes.right_factor :
    ∃! i : H.Hom p.subgroup.scheme, p.subgroup.incl.comp i = v :=
  p.subgroup.immersion.factor v (p.right B ⟨H.generic,rfl⟩)

def Decomposes.injection : H.Hom p.subgroup.scheme := p.right_factor.choose

theorem Decomposes.injection_eq : p.subgroup.incl.comp p.injection = v :=
  p.right_factor.choose_spec.1

theorem Decomposes.injection_at (u : H.Point S) :
    p.subgroup.incl.point (p.injection.point u) = v.point u :=
  congrArg (fun g : H.Hom G => g.point u) p.injection_eq

theorem Decomposes.injection_closed (hv : v.ClosedImmersion) : p.injection.ClosedImmersion := by
  intro b
  obtain ⟨a,ha⟩ := hv b
  exact ⟨p.subgroup.incl.pull a,
    (congrArg (fun g : H.Hom G => g.pull a) p.injection_eq).trans ha⟩

theorem Decomposes.kernel_projection (hn : Normalizes f v) :
    ((p.projection hn).point (R := S)).ker = (p.injection.point (R := S)).range := by
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker,p.projection_point]
  constructor
  · intro h
    refine ⟨p.radical x,p.subgroup.immersion.injective ?_⟩
    have e := p.formula x
    rw [h,map_one,one_mul] at e
    rw [p.injection_at,e]
  rintro ⟨u,rfl⟩
  exact p.torus_eq _ (u := u) (by rw [map_one,one_mul,p.injection_at])

end PhaseTwo.UpperField
