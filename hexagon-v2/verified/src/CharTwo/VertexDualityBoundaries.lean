import CharTwo.VertexDualityRegular

/-!
# Boundaries and the connecting operation

Degree n uses slot n+1 of the augmented complex. In degree zero the
incoming differential is omitted. Division by a regular element gives
the connecting operation on cohomology classes.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}

def Closed (q : ι → T) (S : Finset ι) (z : Hom K P T (n+1)) : Prop :=
  Kills q S z ∧ homD K P T (n+1) z = 0

def Boundary (q : ι → T) (S : Finset ι) (z : Hom K P T (n+1)) : Prop :=
  ∃ b : Hom K P T n, (n = 0 → b = 0) ∧ Kills q S b ∧ homD K P T n b = z

theorem boundary_zero : Boundary q S (0 : Hom K P T (n+1)) :=
  ⟨0,fun _ => rfl,fun _ _ => rfl,map_zero _⟩

theorem boundary_initial {z : Hom K P T 1} : Boundary q S z ↔ z = 0 := by
  constructor
  · rintro ⟨b,hb,_,rfl⟩
    rw [hb rfl,map_zero]
  rintro rfl
  exact boundary_zero

theorem Boundary.sub {x y : Hom K P T (n+1)} (hx : Boundary q S x) (hy : Boundary q S y) :
    Boundary q S (x-y) := by
  obtain ⟨a,ha,ha',rfl⟩ := hx
  obtain ⟨b,hb,hb',rfl⟩ := hy
  exact ⟨a-b,fun h => by rw [ha h,hb h,sub_zero],ha'.sub hb',map_sub _ _ _⟩

theorem Boundary.acted {x : Hom K P T (n+1)} (hx : Boundary q S x) (t : T) :
    Boundary q S (act t x) := by
  obtain ⟨a,ha,ha',rfl⟩ := hx
  exact ⟨act t a,fun h => by rw [ha h,act_zero],ha'.acted t,rfl⟩

theorem Closed.acted {x : Hom K P T (n+1)} (hx : Closed q S x) (t : T) :
    Closed q S (act t x) :=
  ⟨hx.1.acted t,by rw [←act_diff,hx.2,act_zero]⟩

variable [CharP K 2] [DecidableEq ι]

omit [DecidableEq ι] in
theorem diff_diff (b : Hom K P T n) : homD K P T (n+1) (homD K P T n b) = 0 :=
  LinearMap.ext fun x => square K P n (b x)

theorem Regular.connect (hr : Regular q) (hi : i ∉ S) {z : Hom K P T (n+1)}
    (hz : Kills q S z) (he : Boundary q S (act (q i) z)) :
    Boundary q (insert i S) (homD K P T (n+1) z) := by
  cases n with
  | zero =>
    exact ⟨z,fun h => False.elim (Nat.succ_ne_zero _ h),
      hz.enlarge (boundary_initial.mp he),rfl⟩
  | succ n =>
    obtain ⟨b,_,hb,hb'⟩ := he
    obtain ⟨u,hu,he'⟩ := hr.divide hi hb
    refine ⟨z - homD K P T (n+1) u,fun h => False.elim (Nat.succ_ne_zero _ h),
      (hz.sub hu.diff).enlarge ?_,?_⟩
    · rw [act_sub_right,act_diff,he',hb',sub_self]
    rw [map_sub,diff_diff,sub_zero]

theorem connected_cycle {x y : Hom K P T (n+1)} (hx : Closed q S x)
    (hy : Kills q S y) (he : act (q i) y = x) :
    Closed q (insert i S) (homD K P T (n+1) y) :=
  ⟨hy.diff.enlarge (by rw [act_diff,he,hx.2]),diff_diff _⟩

end
end CharTwo.Canonical.Ambient
