import PhaseTwo.IsotypicOrbit
import PhaseTwo.GaloisProjectionRange

/-! # Identifying the action on each summand after extension of scalars -/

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

variable (u : a.I)

def extension : E ⊗[K] a.space u ≃ₗ[E] Entries s (fun i => g.index i = u) :=
  (GaloisProjection.changeEquiv _ _ rfl).trans (g.orbitEquiv u)

def embed : E ⊗[K] a.space u →ₗ[E] N :=
  g.change.e.toLinearMap.comp ((a.space u).subtype.baseChange E)

theorem embed_injective : Function.Injective (g.embed u) :=
  g.change.e.injective.comp (ABDimension.injective_subtype E (a.space u))

theorem mem_embed (x : N) : x ∈ LinearMap.range (g.embed u) ↔
    ∀ i, g.index i ≠ u → ∀ k, s.e x ⟨i,k⟩ = 0 := by
  obtain ⟨y,rfl⟩ := g.change.e.surjective x
  rw [← g.support]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,g.change.e.injective hz⟩
  rintro ⟨z,rfl⟩
  exact ⟨z,rfl⟩

theorem embed_stable (θ : G.frobeniusTwist.Dual) (x : E ⊗[K] a.space u) :
    W.action θ (g.embed u x) ∈ LinearMap.range (g.embed u) := by
  apply (g.mem_embed u _).mpr
  intro i hi k
  have hx := (g.mem_embed u _).mp (LinearMap.mem_range_self (g.embed u) x) i hi k
  apply Subtype.ext
  rw [← s.act_component,hx,Submodule.coe_zero,map_zero]

def component (i : {l : ↥s.support // g.index l = u}) (k : Fin (c i.val.val)) :
    E ⊗[K] a.space u →ₗ[E] GroundSection.induced d i.val.val where
  toFun x := g.extension u x i k
  map_add' x y := congrFun (congrFun (map_add (g.extension u) x y) i) k
  map_smul' b x := congrFun (congrFun (map_smul (g.extension u) b x) i) k

theorem component_apply (i : {l : ↥s.support // g.index l = u}) (k : Fin (c i.val.val))
    (x : E ⊗[K] a.space u) : g.component u i k x = s.e (g.embed u x) ⟨i.val,k⟩ := rfl

end Grouped
end
end PhaseTwo.Isotypic
