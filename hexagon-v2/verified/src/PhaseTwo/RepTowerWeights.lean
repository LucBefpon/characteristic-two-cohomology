import PhaseTwo.RepTowerPoint

/-!
# Lifting invariant functions through the larger centralizer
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

omit h in
theorem constant_weight (S : G.Torus s) (x : G.Point K) (a : A)
    (ha : ∀ t, (x * S.τ t).eval a = x.eval a) :
    x.eval ((Residual.split S).proj 0 a) = x.eval a := by
  classical
  let I := insert 0 ((Residual.split S).support a)
  let f := fun j => x.eval ((Residual.split S).proj j a)
  let g := fun j : CharTwo.Lattice s => if j = 0 then x.eval a else 0
  have hsum : ∑ j ∈ I, (Residual.split S).proj j a = a := by
    refine Eq.trans ?_ ((Residual.split S).sum_proj a)
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      fun _ _ hj => (Residual.split S).zero_outside hj).symm
  have he (t : TorusPoints K s) :
      ∑ j ∈ I, (character j t : K) • f j = ∑ j ∈ I, (character j t : K) • g j := by
    calc
      _ = x.eval (G.rightPull (S.τ t) a) := by
        conv_rhs => rw [← hsum,map_sum,map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [weight_component S j a t,map_smul]
      _ = x.eval a := by rw [Residual.translate,ha]
      _ = _ := by simp [g,I]
  simpa only [f,g,ite_true] using coefficient_eq I f g he 0 (Finset.mem_insert_self _ _)

theorem Tower.lift_invariant
    {a : Hull.Coord (transverse T)}
    (ha : a ∈ (N₀).rightInvariants (inner T).τ.range) :
    ∃ b ∈ (N₁).rightInvariants (inner S).τ.range, (Hull.along h.le).pull b = a := by
  obtain ⟨u,rfl⟩ := Hull.onto J₀ a
  let v := (ι₁).pull u
  refine ⟨(Residual.split (inner S)).proj 0 v,
    zero_iff.mp (weight_component (inner S) 0 v),?_⟩
  apply Hull.separating
  intro x
  apply constant_weight (inner S) ((Hull.along h.le).point x) v
  intro t
  have hi := h.sub (show S.τ t ∈ S.τ.range from ⟨t,rfl⟩)
  obtain ⟨w,hw⟩ := hi
  have he : (Hull.along h.le).point ((inner T).τ w) = (inner S).τ t :=
    Hull.point_inj J₁ hw
  rw [← he,← map_mul]
  exact (invariant_iff (Hull.separating J₀) _).mp ha _ ⟨w,rfl⟩ x


end PhaseTwo.Rep
