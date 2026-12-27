import PhaseTwo.RepTowerCentral
import PhaseTwo.RepTowerWeights

/-!
# Restriction of the first projection to the direct centralizer
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 130000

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
variable (h : Tower S T U q k)
include h
variable {r₀ : (Hull.scheme (transverse T)).Hom (Hull.scheme (transverse U))}
    (he : (Hull.incl (transverse U)).comp r₀ = q.comp (Hull.along h.le))

theorem Tower.restricted :
    ∃! u : (N₀).Hom (N₂), (ι₂).comp u = q.comp (Hull.along h.le) :=
  restrict_hull (H := J₂) (q.comp (Hull.along h.le)) (Hull.separating J₀) h.into

include he

theorem Tower.restricted_point (x : (N₀).Point K) :
    (ι₂).point (r₀.point x) = q.point ((Hull.along h.le).point x) :=
  congrArg (fun φ : (N₀).Hom Q => φ.point x) he

theorem Tower.restricted_onto : Function.Surjective (r₀.point (R := K)) := by
  intro z
  obtain ⟨x,hx,hz⟩ := h.onto (belongs (central_closed U) z)
  let y := Hull.member J₀ hx
  have hy : (Hull.along h.le).point y = x := by
    apply Hull.point_inj J₁
    rw [Hull.incl_along,Hull.incl_member]
  refine ⟨y,Hull.point_inj J₂ ?_⟩
  rw [h.restricted_point he,hy,hz]

theorem Tower.restricted_inj : Function.Injective r₀.pull := by
  intro a b hab
  apply Hull.separating J₂
  intro x
  obtain ⟨y,rfl⟩ := h.restricted_onto he x
  rw [Hom.point_eval,Hom.point_eval,hab]

theorem Tower.restricted_torus (x : (N₀).Point K) :
    r₀.point x ∈ (inner U).τ.range ↔ x ∈ (inner T).τ.range := by
  rw [inner_range,inner_range]
  change (ι₂).point (r₀.point x) ∈ U.τ.range ↔ (ι₀).point x ∈ T.τ.range
  rw [h.restricted_point he,h.pre,Hull.incl_along]

theorem Tower.restricted_fixed (b : Hull.Coord (transverse U)) :
    r₀.pull b ∈ (N₀).rightInvariants (inner T).τ.range ↔
      b ∈ (N₂).rightInvariants (inner U).τ.range := by
  rw [invariant_iff (Hull.separating _),invariant_iff (Hull.separating _)]
  constructor
  · intro ha z hz y
    obtain ⟨x,rfl⟩ := h.restricted_onto he z
    obtain ⟨w,rfl⟩ := h.restricted_onto he y
    rw [← map_mul,Hom.point_eval,Hom.point_eval]
    exact ha _ ((h.restricted_torus he _).mp hz) w
  intro hb z hz y
  rw [← Hom.point_eval,← Hom.point_eval,map_mul]
  exact hb _ ((h.restricted_torus he _).mpr hz) _

theorem Tower.restricted_range
    (hq : ∀ b ∈ (N₁).rightInvariants (inner S).τ.range, ∃ c, q.pull c = b)
    {a : Hull.Coord (transverse T)}
    (ha : a ∈ (N₀).rightInvariants (inner T).τ.range) :
    ∃ b ∈ (N₂).rightInvariants (inner U).τ.range, r₀.pull b = a := by
  obtain ⟨b,hb,rfl⟩ := h.lift_invariant ha
  obtain ⟨c,rfl⟩ := hq b hb
  have hm : r₀.pull ((ι₂).pull c) = (Hull.along h.le).pull (q.pull c) :=
    congrArg (fun φ : (N₀).Hom Q => φ.pull c) he
  refine ⟨(ι₂).pull c,(h.restricted_fixed he _).mp ?_,hm⟩
  rw [hm]
  exact ha


end PhaseTwo.Rep
