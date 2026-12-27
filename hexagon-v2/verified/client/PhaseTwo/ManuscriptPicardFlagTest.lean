import PhaseTwo.ManuscriptPicardFlagPair

/-!
# A geometric field and tangent test for Springer flags

For a fixed geometric unipotent element, the dual-number test
uses constant unipotent coordinates downstairs, allowing arbitrary
infinitesimal variation of the flags.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T S D : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    [CommRing S] [Algebra K S] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {j : H.Hom G} {i : N.Hom G} {p : ℕ}

namespace Incidence

open CharTwo.Symbol.Jets

def Admits (i : N.Hom G) (x g : G.Point T) : Prop :=
  g⁻¹ * x * g ∈ (i.point (R := T)).range

theorem Admits.extend {x g : G.Point T} (h : Admits i x g) (f : T →ₐ[K] S) :
    Admits i (Point.extend f x) (Point.extend f g) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨Point.extend f u,by
    change Point.extend f (i.point u) = _
    rw [hu,map_mul,map_mul,map_inv]⟩

theorem Admits.power [IsAlgClosed L] (d : Upper p i) {x g : G.Point L} (h : Admits i x g) :
    Power p x := by
  obtain ⟨u,hu⟩ := h
  have he := ((d.power L u).map i).conjugate g
  rw [hu,show g * (g⁻¹*x*g) * g⁻¹ = x by group] at he
  exact he

theorem Admits.flag {x g : G.Point T} {z : G.Point T} (h : Admits i x g)
    (hz : z ∈ (j.point (R := T)).range)
    (hn : ∀ (b : H.Point T) (u : N.Point T), (j.point b)⁻¹ * i.point u * j.point b ∈
      (i.point (R := T)).range) : Admits i x (g*z) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨b,rfl⟩ := hz
  unfold Admits
  rw [show (g*j.point b)⁻¹*x*(g*j.point b) = (j.point b)⁻¹*(g⁻¹*x*g)*j.point b by group,← hu]
  exact hn _ _

/-- The geometric fibre has a single flag, also on first-order points. -/
def Fibre (i : N.Hom G) (j : H.Hom G) (x : G.Point L) : Prop :=
  ∀ g h : G.Point (Trunc L 2),
    Admits i (Point.extend (constant K L) x) g →
    Admits i (Point.extend (constant K L) x) h →
    g⁻¹ * h ∈ (j.point (R := Trunc L 2)).range

def Geometric (p : ℕ) (i : N.Hom G) (j : H.Hom G) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (x : G.Point L),
    Power p x → GenericAt p x → Fibre i j x

theorem value_constant (c : L) : DualTest.origin K L (constant K L c) = c := by
  change DualTest.origin K L (cut K 2 (C c)) = _
  rw [DualTest.origin_cut,coeff_C_zero]

theorem Fibre.points {x g h : G.Point L} (d : Fibre i j x) (hg : Admits i x g)
    (hh : Admits i x h) : g⁻¹*h ∈ (j.point (R := L)).range := by
  obtain ⟨u,hu⟩ := d _ _ (hg.extend (constant K L)) (hh.extend (constant K L))
  refine ⟨Point.extend (DualTest.origin K L) u,?_⟩
  change Point.extend (DualTest.origin K L) (j.point u) = _
  rw [hu,← map_inv,← map_mul]
  exact Point.ext (AlgHom.ext fun _ => value_constant _)

theorem generic_extend {x : G.Point T} (h : GenericAt p x) (f : T →ₐ[K] S) :
    GenericAt p (Point.extend f x) := fun a ha => (h a ha).map f

theorem Geometric.points (d : Geometric p i j) (u : Upper p i) [IsAlgClosed L]
    {x g h : G.Point T} (f : T →ₐ[K] L) (hx : GenericAt p x) (hg : Admits i x g)
    (hh : Admits i x h) :
    Point.extend f (g⁻¹*h) ∈ (j.point (R := L)).range := by
  rw [map_mul,map_inv]
  exact (d L _ ((hg.extend f).power u) (generic_extend hx f)).points (hg.extend f) (hh.extend f)

theorem Geometric.test (d : Geometric p i j) (u : Upper p i) [IsAlgClosed L] {J : Ideal T}
    (w : Probe K J L) {x g z z' : G.Point T} (hx : GenericAt p x) (hg : Admits i x g)
    (hz : Admits i x (g*z)) (hz' : Admits i x (g*z')) (hm : ∀ a, z.eval a - z'.eval a ∈ J) :
    Point.extend w.test (pair hm) ∈ (j.point (R := Trunc L 2)).range := by
  let f := diagonal K J
  let y := Point.extend f x
  let r := Point.extend f g
  have hr : Admits i y r := hg.extend f
  have hs : Admits i y (r * pair hm) := by
    apply in_range u.closed
    · rw [map_mul,map_mul,map_inv,map_mul]
      exact hz
    · rw [map_mul,map_mul,map_inv,map_mul]
      exact hz'
  have he : Point.extend w.test y = Point.extend (constant K L) (Point.extend w.q x) :=
    Point.ext (AlgHom.ext fun _ => w.diagonal_test _)
  have hf := d L _ ((hg.extend w.q).power u) (generic_extend hx w.q)
  have h₁ := hr.extend w.test
  have h₂ := hs.extend w.test
  rw [he] at h₁ h₂
  have h₃ := hf _ _ h₁ h₂
  rwa [map_mul,inv_mul_cancel_left] at h₃

end Incidence

end PhaseTwo.ManuscriptPicard.Unipotent
