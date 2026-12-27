import PhaseTwo.IsotypicGrouped

/-! # A concrete direct sum of the copies indexed by one orbit -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
open GroundFiltration GroundSection
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    (s : Split d W m c)
variable {K A M : Type} [Field K] [Algebra K E] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {H : AffineGroup K A} {V : H.Representation M}
    {P Q : Submodule K M} {j : G.frobeniusTwist.Isomorphism (H.extendField E)}
open HeightKernel GaloisLayer
namespace Grouped
variable {s} {a : Decomposition V P Q} (g : Grouped j s a)

abbrev Entries (s : Split d W m c) (r : ↥s.support → Prop) :=
  (i : {l : ↥s.support // r l}) → Fin (c i.val.val) → GroundSection.induced d i.val.val

variable (r : ↥s.support → Prop) (U : Submodule E (E ⊗[K] Piece P Q))
    (hU : ∀ x, x ∈ U ↔ ∀ i, ¬ r i → ∀ k, s.e (g.change.e x) ⟨i,k⟩ = 0)

def cutMap : U →ₗ[E] Entries s r where
  toFun x i k := s.e (g.change.e x.val) ⟨i.val,k⟩
  map_add' x y := by
    funext i k
    exact congrFun ((congrArg s.e (map_add g.change.e x.val y.val)).trans
      (map_add s.e _ _)) ⟨i.val,k⟩
  map_smul' c x := by
    funext i k
    exact congrFun ((congrArg s.e (map_smul g.change.e c x.val)).trans
      (map_smul s.e _ _)) ⟨i.val,k⟩

include hU in
theorem cut_bijective : Function.Bijective (g.cutMap r U) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply g.change.e.injective
    apply s.e.injective
    funext ⟨i,k⟩
    by_cases hi : r i
    · exact congrFun (congrFun h ⟨i,hi⟩) k
    · exact ((hU _).mp x.property _ hi k).trans ((hU _).mp y.property _ hi k).symm
  intro y
  let z : Block d s.support c := fun l => if h : r l.1 then y ⟨l.1,h⟩ l.2 else 0
  obtain ⟨x,hx⟩ := (g.change.e.trans s.e).surjective z
  change s.e (g.change.e x) = z at hx
  have hu : x ∈ U := by
    apply (hU _).mpr
    intro i hi k
    rw [hx]
    exact dite_eq_right hi
  refine ⟨⟨x,hu⟩,?_⟩
  funext i k
  change s.e (g.change.e x) ⟨i.val,k⟩ = _
  rw [hx]
  exact dite_eq_left i.property

def cutEquiv : U ≃ₗ[E] Entries s r :=
  LinearEquiv.ofBijective _ (g.cut_bijective r U hU)

def orbitEquiv (u : a.I) :
    (a.space u).baseChange E ≃ₗ[E] Entries s (fun i => g.index i = u) :=
  g.cutEquiv _ _ (g.support u)

theorem orbitEquiv_apply (u : a.I) (x : (a.space u).baseChange E)
    (i : {l : ↥s.support // g.index l = u}) (k : Fin (c i.val.val)) :
    g.orbitEquiv u x i k = s.e (g.change.e x.val) ⟨i.val,k⟩ := rfl

end Grouped
end
end PhaseTwo.Isotypic
