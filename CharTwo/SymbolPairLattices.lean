import CharTwo.SymbolPairIndependence

/-!
# Integral lattices and numerical invariants of a positive pair

The lattice isomorphisms are pullback on characters and inverse pushforward
on cocharacters. Both degrees are integral, including on arbitrary weights.
The subspaces and monoids are identified before extending any coefficient ring.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)

theorem character_eq (a : J.P) (t : TorusPoints K F.rank) :
    character a (pullPoints K c.e.toLinearMap t) = character (c.e a) t :=
  character_pull _ _ _

theorem character_at (a : J.P) {t : TorusPoints K F.rank} {u : TorusPoints K J.rank}
    (h : J.T.τ u = i.hom.point (F.T.τ t)) : character a u = character (c.e a) t := by
  rw [J.T.injective (h.trans (c.pull t)),c.character_eq]

private theorem dual_inverse {r s : ℕ} (u : Lattice r ≃ₗ[ℤ] Lattice s) (y : Lattice s) :
    dualMap u.symm.toLinearMap (dualMap u.toLinearMap y) = y := by
  funext j
  change Lattice.pair (u.symm.toLinearMap (unitVector j)) (dualMap u.toLinearMap y) = y j
  rw [dual_pair]
  change Lattice.pair (u (u.symm (unitVector j))) y = y j
  rw [u.apply_symm_apply,← pair_unit y j]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Cocharacters on the target, transported along the inverse isomorphism. -/
def co : J.Y ≃ₗ[ℤ] F.Y where
  toFun := dualMap c.e.symm.toLinearMap
  invFun := dualMap c.e.toLinearMap
  left_inv := dual_inverse c.e.symm
  right_inv := dual_inverse c.e
  map_add' a b := funext fun _ => pair_add _ a b
  map_smul' n a := by
    funext j
    change Lattice.pair _ (n • a) = n * Lattice.pair _ a
    rw [Lattice.pair,Lattice.pair,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cocharacter_eq (y : J.Y) (z : Kˣ) :
    i.hom.point (F.T.τ (cocharacter (c.co y) z)) = J.T.τ (cocharacter y z) := by
  rw [c.pull,pull_cochar]
  exact congrArg (fun u => J.T.τ (cocharacter u z)) (c.co.symm_apply_apply y)

theorem pair (a : J.P) (y : J.Y) :
    Lattice.pair (c.e a) (c.co y) = Lattice.pair a y := c.chart.transposes a y

variable (b : F.Data) (d : J.Data)

theorem root (a : J.P) : c.e a ∈ b.roots ↔ a ∈ d.roots :=
  c.chart.root d (i.moveData b) a

theorem roots : d.roots.image c.e = b.roots := c.chart.roots d (i.moveData b)

theorem simpleRoots :
    (Flag.Data.simpleRoots (F := J) d.roots).image c.e =
      Flag.Data.simpleRoots (F := F) b.roots := by
  ext a
  obtain ⟨a,rfl⟩ := c.e.surjective a
  simp only [Finset.mem_image,c.e.injective.eq_iff,exists_eq_right,Flag.Data.mem_simpleRoots]
  rw [← c.roots b d]
  rw [Finset.forall_mem_image]
  simp only [Finset.forall_mem_image,← map_add,ne_eq,c.e.injective.eq_iff]
  simp only [Finset.mem_image,c.e.injective.eq_iff,exists_eq_right]

include c in
theorem N : b.N = d.N := (c.chart.N d (i.moveData b)).symm

section
variable [Infinite K]

theorem coroot {a : J.P} (ha : a ∈ d.roots) : b.coroot (c.e a) = c.co (d.coroot a) :=
  c.chart.coroot d (i.moveData b) ha

theorem twiceRho : b.twiceRho = c.co d.twiceRho := by
  rw [Flag.Data.twiceRho,Flag.Data.twiceRho,← c.roots b d,Finset.sum_image c.e.injective.injOn,
    map_sum]
  exact Finset.sum_congr rfl fun _ h => c.coroot b d h

theorem height (a : J.P) : b.height (c.e a) = d.height a := c.chart.height d (i.moveData b) a

theorem dominant (a : J.P) : b.Dominant (c.e a) ↔ d.Dominant a :=
  c.chart.dominant d (i.moveData b) a

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] (red : H.Reductive)

include red in
theorem cascade : d.cascade.image c.e = b.cascade := c.chart.cascade d (i.moveData b) red

include red in
theorem η : b.η = c.co d.η := c.chart.η d (i.moveData b) red

include red in
theorem degree (a : J.P) : b.degree (c.e a) = d.degree a :=
  c.chart.degree d (i.moveData b) red a

include red in
theorem longest (a : J.P) : b.w₀ (c.e a) = c.e (d.w₀ a) :=
  c.chart.longest d (i.moveData b) red a

include red in
theorem gamma (a : J.P) : c.e a ∈ b.Γ ↔ a ∈ d.Γ := c.chart.gamma d (i.moveData b) red a

include red in
theorem lambda (a : J.P) : c.e a ∈ b.Λ ↔ a ∈ d.Λ := c.chart.lambda d (i.moveData b) red a

def gammaEquiv : d.Γ ≃ₗ[ℤ] b.Γ := c.e.ofSubmodules _ _ (by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext a
  obtain ⟨a,rfl⟩ := c.e.surjective a
  rw [Submodule.mem_comap,LinearEquiv.coe_coe,c.e.symm_apply_apply,c.gamma b d red])

def lambdaEquiv : d.Λ ≃+ b.Λ where
  toFun a := ⟨c.e a,(c.lambda b d red _).mpr a.property⟩
  invFun a := ⟨c.e.symm a,(c.lambda b d red _).mp (by rw [c.e.apply_symm_apply];exact a.property)⟩
  left_inv a := Subtype.ext (c.e.symm_apply_apply a)
  right_inv a := Subtype.ext (c.e.apply_symm_apply a)
  map_add' a x := Subtype.ext (map_add c.e a.val x.val)

theorem gammaEquiv_val (a : d.Γ) : (c.gammaEquiv b d red a).val = c.e a.val := rfl

theorem lambdaEquiv_val (a : d.Λ) : (c.lambdaEquiv b d red a).val = c.e a.val := rfl

include c red in
theorem r : b.r = d.r := (c.chart.r d (i.moveData b) red).symm

include c red in
theorem D : b.D = d.D := (c.chart.D d (i.moveData b) red).symm

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
