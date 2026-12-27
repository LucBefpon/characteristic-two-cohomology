import PhaseTwo.NormalOrbitGrouped
import PhaseTwo.GaloisProjectionRange

/-! # Each descended space is exactly the product over the supported orbit -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.Isomorphism (H.extendField E)}
    {s : Split d W m} {a : Decomposition V P Q}

namespace Grouped
variable (g : Grouped j s a) (u : a.I)

abbrev Entries (s : Split d W m) (r : ↥s.support → Prop) :=
  (i : {l : ↥s.support // r l}) → induced d i.val.val.val

variable (r : ↥s.support → Prop) (U : Submodule E (E ⊗[K] Piece P Q))
    (hU : ∀ x, x ∈ U ↔ ∀ i, ¬ r i → s.read i (g.change.e x) = 0)

def cutMap : U →ₗ[E] Entries s r :=
  LinearMap.pi fun i => (s.read i.val).comp (g.change.e.toLinearMap.comp U.subtype)

include hU in
theorem cut_bijective : Function.Bijective (g.cutMap r U) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply g.change.e.injective
    apply s.read_ext
    intro i
    by_cases hi : r i
    · exact congrFun h ⟨i,hi⟩
    exact ((hU _).mp x.property _ hi).trans ((hU _).mp y.property _ hi).symm
  intro y
  let z : (i : s.support) → induced d i.val.val := fun i => if h : r i then y ⟨i,h⟩ else 0
  obtain ⟨w,h⟩ := s.read_onto z
  obtain ⟨x,rfl⟩ := g.change.e.surjective w
  have hu : x ∈ U := (hU _).mpr fun i hi => (h i).trans (dite_eq_right hi)
  exact ⟨⟨x,hu⟩,funext fun i => (h i.val).trans (dite_eq_left i.property)⟩

def cutEquiv : U ≃ₗ[E] Entries s r :=
  LinearEquiv.ofBijective _ (g.cut_bijective r U hU)

def extension : E ⊗[K] a.space u ≃ₗ[E] Entries s (fun i => g.index i = u) :=
  (GaloisProjection.changeEquiv _ _ rfl).trans (g.cutEquiv _ _ (g.support u))

def embed : E ⊗[K] a.space u →ₗ[E] N :=
  g.change.e.toLinearMap.comp ((a.space u).subtype.baseChange E)

theorem embed_injective : Function.Injective (g.embed u) :=
  g.change.e.injective.comp (ABDimension.injective_subtype E (a.space u))

theorem mem_embed (x : N) : x ∈ LinearMap.range (g.embed u) ↔
    ∀ i, g.index i ≠ u → s.read i x = 0 := by
  obtain ⟨y,rfl⟩ := g.change.e.surjective x
  rw [← g.support]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,g.change.e.injective hz⟩
  rintro ⟨z,rfl⟩
  exact ⟨z,rfl⟩

theorem embed_stable (θ : G.Dual) (x : E ⊗[K] a.space u) :
    W.action θ (g.embed u x) ∈ LinearMap.range (g.embed u) := by
  apply (g.mem_embed u _).mpr
  intro i hi
  rw [s.read_action,(g.mem_embed u _).mp (LinearMap.mem_range_self _ x) i hi,map_zero]

def component (i : {l : ↥s.support // g.index l = u}) :
    E ⊗[K] a.space u →ₗ[E] induced d i.val.val.val :=
  (LinearMap.proj i).comp (g.extension u).toLinearMap

theorem component_apply (i : {l : ↥s.support // g.index l = u}) (x : E ⊗[K] a.space u) :
    g.component u i x = s.read i.val (g.embed u x) := rfl

end Grouped
end PhaseTwo.NormalOrbit
