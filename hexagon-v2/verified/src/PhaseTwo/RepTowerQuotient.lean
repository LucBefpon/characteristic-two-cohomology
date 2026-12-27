import PhaseTwo.RepTowerIso
import PhaseTwo.RepTowerRestrict

/-!
# Canonical comparison of the direct and iterated central quotients
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}
variable [IsAlgClosed K] {S : G.Torus s} {T : G.Torus r} {U : Q.Torus t}
    {q : (Hull.scheme (transverse S)).Hom Q} {k : M.Hom (Hull.scheme (transverse S))}
local notation "J₁" => transverse S
local notation "J₂" => transverse U
local notation "J₀" => transverse T
local notation "N₁" => Hull.scheme (transverse S)
local notation "N₂" => Hull.scheme (transverse U)
local notation "N₀" => Hull.scheme (transverse T)
local notation "ι₁" => Hull.incl (transverse S)
local notation "ι₂" => Hull.incl (transverse U)
local notation "ι₀" => Hull.incl (transverse T)

abbrev residual (T : G.Torus r) :=
  quotientGroup (Hull.separating (transverse T)) (inner_central T)

abbrev residualMap (T : G.Torus r) : (Hull.scheme (transverse T)).Hom (residual T) :=
  projection (Hull.separating (transverse T)) (inner_central T)

variable (h : Tower S T U q k)
    (hq : ∀ b ∈ (Hull.scheme (transverse S)).rightInvariants (inner S).τ.range, ∃ c, q.pull c = b)

include h hq in
theorem Tower.quotient :
    ∃ (r₀ : (N₀).Hom (N₂)) (i : (residual T).Isomorphism (residual U)),
      (ι₂).comp r₀ = q.comp (Hull.along h.le) ∧
      i.hom.comp (residualMap T) = (residualMap U).comp r₀ := by
  obtain ⟨r₀,he,_⟩ := h.restricted
  let a := residualMap T
  let b := (residualMap U).comp r₀
  have hi : Function.Injective a.pull := Subtype.val_injective
  have hj : Function.Injective b.pull := (h.restricted_inj he).comp Subtype.val_injective
  have hr : a.pull.range = b.pull.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy,hy'⟩ := h.restricted_range he hq x.property
      exact ⟨⟨y,hy⟩,hy'⟩
    rintro _ ⟨y,rfl⟩
    have hy := (h.restricted_fixed he _).mpr y.property
    exact ⟨⟨_,hy⟩,rfl⟩
  obtain ⟨i,hi'⟩ := tower_iso a b hi hj hr
  exact ⟨r₀,i,he,hi'⟩


end PhaseTwo.Rep
