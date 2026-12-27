import PhaseTwo.RepTowerConnect
import PhaseTwo.RepTowerTorus

/-!
# Commutation and connected centralizers in a tower of torus quotients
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

structure Tower (S : G.Torus s) (T : G.Torus r) (U : Q.Torus t)
    (q : (Hull.scheme (transverse S)).Hom Q) (k : M.Hom (Hull.scheme (transverse S))) : Prop where
  ker : ∀ x : (Hull.scheme (transverse S)).Point K,
    q.point x = 1 ↔ x ∈ (inner S).τ.range
  bijective : Function.Bijective ((q.comp k).point (R := K))
  square : Local.Squares (q.comp k).pull.toRingHom
  sub : S.τ.range ≤ T.τ.range
  image : (Hull.pre (transverse S) T.τ.range).map q.point = U.τ.range

variable (h : Tower S T U q k)
include h

theorem Tower.le : J₀ ≤ J₁ := by
  unfold transverse
  rw [S.central_top]
  apply subset_neutral _ (T.central_connected ⊤) (Subgroup.one_mem _)
  intro x hx
  apply Subgroup.mem_centralizer_iff.mpr
  exact fun _ hz => swap T hx (h.sub hz)

theorem Tower.kernel_sub {x : (N₁).Point K} (hx : q.point x = 1) :
    (ι₁).point x ∈ T.τ.range := by
  have he := (h.ker x).mp hx
  rw [inner_range] at he
  exact h.sub he

theorem Tower.decompose (x : (N₁).Point K) :
    ∃ m : M.Point K, ∃ c ∈ Subgroup.center ((N₁).Point K), x = k.point m * c ∧
      (q.comp k).point m = q.point x := by
  obtain ⟨m,hm⟩ := h.bijective.surjective (q.point x)
  refine ⟨m,(k.point m)⁻¹*x,inner_central S ((h.ker _).mp ?_),
    (mul_inv_cancel_left _ _).symm,hm⟩
  change q.point (k.point m) = _ at hm
  rw [map_mul,map_inv,hm,inv_mul_cancel]

theorem Tower.lift_commute {x y : (N₁).Point K} (he : q.point x * q.point y = q.point y * q.point x) :
    x * y = y * x := by
  obtain ⟨m,c,hc,hx,hm⟩ := h.decompose x
  obtain ⟨n,b,hb,hy,hn⟩ := h.decompose y
  have hk : k.point m * k.point n = k.point n * k.point m := by
    rw [← map_mul,← map_mul]
    apply congrArg k.point
    apply h.bijective.injective
    rw [map_mul,map_mul,hm,hn,he]
  rw [hx,hy,mul_assoc,← Subgroup.mem_center_iff.mp hc (k.point n*b),
    ← mul_assoc,← mul_assoc,hk,mul_assoc (k.point n),Subgroup.mem_center_iff.mp hb (k.point m)]
  group


end PhaseTwo.Rep
