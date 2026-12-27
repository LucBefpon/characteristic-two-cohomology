import PhaseTwo.RepTowerPoint

/-!
# The projection takes one connected centralizer onto the other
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
variable (h : Tower S T U q k)
include h

theorem Tower.pre {x : (N₁).Point K} :
    q.point x ∈ U.τ.range ↔ (ι₁).point x ∈ T.τ.range := by
  rw [← h.image]
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  have hz := h.kernel_sub (x := y⁻¹*x) (by rw [map_mul,map_inv,he,inv_mul_cancel])
  rw [map_mul,map_inv] at hz
  have hm := T.τ.range.mul_mem (show (ι₁).point y ∈ T.τ.range from hy) hz
  rwa [mul_inv_cancel_left] at hm

theorem Tower.lift {x : (N₁).Point K} (hx : q.point x ∈ J₂) :
    (ι₁).point x ∈ Subgroup.centralizer (T.τ.range : Set (G.Point K)) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro a ha
  have he := h.le (T.le_central le_top ha)
  let b := Hull.member J₁ he
  have hb : q.point b ∈ U.τ.range := h.pre.mpr ha
  have hc : b * x = x * b := h.lift_commute (swap U hx hb)
  change (ι₁).point b * (ι₁).point x = (ι₁).point x * (ι₁).point b
  rw [← map_mul,hc,map_mul]

theorem Tower.onto {y : Q.Point K} (hy : y ∈ J₂) :
    ∃ x : (N₁).Point K, (ι₁).point x ∈ J₀ ∧ q.point x = y := by
  obtain ⟨m,rfl⟩ := h.bijective.surjective y
  have hc := connected_square_lift (U.central_connected ⊤) h.bijective h.square
  have hd := connected_push hc ((ι₁).comp k)
  refine ⟨k.point m,?_,rfl⟩
  unfold transverse
  rw [T.central_top]
  apply subset_neutral _ hd _ (show ((ι₁).comp k).point m ∈ _ from ⟨m,hy,rfl⟩)
  · rintro _ ⟨z,hz,rfl⟩
    exact h.lift (x := k.point z) hz
  refine ⟨1,?_,map_one _⟩
  change (q.comp k).point 1 ∈ J₂
  rw [map_one]
  exact Subgroup.one_mem _

omit h [IsAlgClosed K] in
theorem tower_central_connected :
    (N₀).Connected (Set.univ : Set ((N₀).Point K)) := by
  apply (Hull.image_connected _ _).mp
  rw [Set.image_univ]
  change G.Connected (((ι₀).point (R := K)).range : Set (G.Point K))
  rw [Hull.rational J₀ (central_closed T)]
  exact T.central_connected ⊤

theorem Tower.into (x : (N₀).Point K) :
    q.point ((Hull.along h.le).point x) ∈ J₂ := by
  let f := q.comp (Hull.along h.le)
  have hd := connected_push (tower_central_connected (T := T)) f
  unfold transverse
  rw [U.central_top]
  apply subset_neutral _ hd ⟨1,Set.mem_univ _,map_one _⟩
    (show f.point x ∈ _ from ⟨x,Set.mem_univ _,rfl⟩)
  rintro _ ⟨z,_,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  rw [← h.image] at hb
  obtain ⟨a,ha,rfl⟩ := hb
  have he : a * (Hull.along h.le).point z = (Hull.along h.le).point z * a := by
    apply Hull.point_inj
    rw [map_mul,map_mul,Hull.incl_along]
    exact swap T (belongs (central_closed T) z) ha
  change q.point a * q.point ((Hull.along h.le).point z) = _
  rw [← map_mul,he,map_mul]
  rfl


end PhaseTwo.Rep
