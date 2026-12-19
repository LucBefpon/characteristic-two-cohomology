import CharTwo.SymbolProperHeight
import CharTwo.SymbolPeterWeyl

/-!
# Preservation of the central coordinates in the two-sided argument

Every root parameter commutes with the central cocharacters. Thus a root
translation changes a weight only within a fixed collection of central
coordinates. Raising and lowering in ordinary height imply the same
strict inequalities in the auxiliary proper height, both on functions
and after restricting the action to the diagonal.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {F : G.Flag}
  {d : F.Data} {π : Action K (G.Point K) M}

def CommutesCentral (d : F.Data) (u : G.Point K) : Prop :=
  ∀ k z, F.T.τ (cocharacter (d.central k) z) * u = u * F.T.τ (cocharacter (d.central k) z)

def commutesCentral (d : F.Data) : Submonoid (G.Point K) where
  carrier := {u | d.CommutesCentral u}
  one_mem' := fun k z => by rw [mul_one,one_mul]
  mul_mem' := by
    intro x y hx hy k z
    rw [← mul_assoc,hx k z,mul_assoc,hy k z,← mul_assoc]

theorem parameter_commutes {α : F.P} (p : F.Parameter α)
    (h : ∀ k, Lattice.pair α (d.central k) = 0) (x : K) : d.CommutesCentral (p.u x) := by
  intro k z
  apply mul_inv_eq_iff_eq_mul.mp
  rw [p.scales,character_pair,h,zpow_zero,Units.val_one,one_mul]

theorem RootGroups.upper_commutes (r : d.RootGroups) {u : G.Point K} (hu : u ∈ F.U) :
    d.CommutesCentral u := by
  have hs : Submonoid.closure {u | ∃ a, ∃ h : a ∈ d.roots, ∃ x, (r.root a h).plus.u x = u} ≤
      d.commutesCentral := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a,h,x,rfl⟩
    exact parameter_commutes _ (d.central_root a h) x
  exact hs (r.upper hu)

theorem RootGroups.lower_commutes (r : d.RootGroups) {u : G.Point K} (hu : u ∈ F.Uminus) :
    d.CommutesCentral u := by
  have hs : Submonoid.closure {u | ∃ a, ∃ h : a ∈ d.roots, ∃ x, (r.root a h).minus.u x = u} ≤
      d.commutesCentral := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨a,h,x,rfl⟩
    exact parameter_commutes _ (fun k => by rw [neg_pair,d.central_root a h,neg_zero]) x
  exact hs (r.lower hu)

theorem torus_commutes (d : F.Data) {t : G.Point K} (ht : t ∈ F.T.τ.range) :
    d.CommutesCentral t := by
  obtain ⟨v,rfl⟩ := MonoidHom.mem_range.mp ht
  intro k z
  rw [← map_mul,mul_comm, map_mul]

theorem RootGroups.central (r : d.RootGroups) (B : BigCell d.weights) (u : G.Point K) :
    d.CommutesCentral u := by
  intro k z
  let t := F.T.τ (cocharacter (d.central k) z)
  have he : ∀ a : A, G.regularL t⁻¹ a = G.regularR t a := by
    intro a
    apply sub_eq_zero.mp
    apply B.opposite_dense
    intro x hx q hq y hy
    have hc : d.CommutesCentral (x⁻¹*q⁻¹*y⁻¹) :=
      d.commutesCentral.mul_mem
        (d.commutesCentral.mul_mem (r.upper_commutes (unipotents_inv hx))
          (d.torus_commutes (F.T.τ.range.inv_mem hq))) (r.lower_commutes (unipotents_inv hy))
    rw [map_sub,Pi.sub_apply,regular_left,regular_right,inv_inv,sub_eq_zero]
    exact congrArg (fun g : G.Point K => g.eval a) (hc k z)
  apply Point.ext
  apply AlgHom.ext
  intro a
  have h := congrFun (congrArg G.regular (he a)) u
  rwa [regular_left,regular_right,inv_inv] at h

theorem CommutesCentral.projection {u : G.Point K} (h : d.CommutesCentral u)
    (s : d.weights.Split π) {i j : F.P} {x : M} (hx : x ∈ d.weights.eig π i)
    (hn : s.proj j (π u x - x) ≠ 0) : d.centralSize i = d.centralSize j := by
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun z : ℤ => |z|)
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  have hh := cocharacter_proj d s (d.central k) z j (π u x - x)
  rw [map_sub,← mul_apply_eq_comp,← map_mul,h k z,map_mul,mul_apply_eq_comp,
    cocharacter_eig d hx,map_smul,← smul_sub,map_smul] at hh
  rw [zpow_sub,mul_inv_eq_one]
  exact Units.ext (smul_left_injective K hn hh)

theorem bounded_split (s : d.weights.Split π) : d.boundedWeights.Split π := s

theorem RootGroups.bounded_raises (r : d.RootGroups) (s : d.weights.Split π) (h : s.Raises) :
    (bounded_split s).Raises := by
  intro u hu i x hx j hj
  by_contra hn
  have he := (r.upper_commutes hu).projection s (i := i) (j := j) hx hn
  change d.height j + d.centralSize j ≤ d.height i + d.centralSize i at hj
  exact hn (h u hu i x hx j (show d.height j ≤ d.height i by omega))

theorem RootGroups.bounded_lowers (r : d.RootGroups) (s : d.weights.Split π) (h : s.Lowers) :
    (bounded_split s).Lowers := by
  intro u hu i x hx j hj
  by_contra hn
  have he := (r.lower_commutes hu).projection s (i := i) (j := j) hx hn
  change d.height i + d.centralSize i ≤ d.height j + d.centralSize j at hj
  exact hn (h u hu i x hx j (show d.height i ≤ d.height j by omega))

def RootGroups.bounded (r : d.RootGroups) (B : BigCell d.weights) : BigCell d.boundedWeights where
  unit := ⟨B.unit.torus,B.unit.upper,B.unit.lower,B.unit.χ⟩
  add := d.boundedSum
  split := bounded_split B.split
  up := r.bounded_raises B.split B.up
  down := r.bounded_lowers B.split B.down
  diagonalUp := r.bounded_raises B.diagonal_split B.diagonal_raises
  n := B.n
  inv := B.inv
  upper_inv := B.upper_inv
  opposite := B.opposite
  torus := B.torus
  normalizes := B.normalizes
  dense := B.dense

end
end CharTwo.AffineGroup.Flag.Data
