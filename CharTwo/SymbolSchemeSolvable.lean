import CharTwo.SymbolSchemeCommutator
import CharTwo.SymbolSchemeConnected

/-!
# Solvability of closed reduced subgroup schemes

Solvability on ground points implies a single bound on the derived
length over every test algebra. We take closures at each step because
the intermediate abstract commutator subgroups need not be closed.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped commutatorElement
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {D : AffineGroup K B}

def SchemeSolvable (G : AffineGroup K A) : Prop :=
  ∃ n : ℕ, ∀ (S : Type) [CommRing S] [Algebra K S],
    Subgroup.derivedSeries (G.Point S) n = ⊥

theorem Hull.bot_range (G : AffineGroup K A) (S : Type) [CommRing S] [Algebra K S] :
    ((incl (⊥ : Subgroup (G.Point K))).point (R := S)).range = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  apply Point.ext
  apply AlgHom.ext
  intro a
  have h := ((points _ x).mp hx) (a - algebraMap K A (G.ε a)) (by
    intro g hg
    change g = 1 at hg
    rw [hg,map_sub,AlgHom.commutes,Point.one_eval,sub_self])
  rw [map_sub,AlgHom.commutes] at h
  rw [Point.one_eval]
  exact sub_eq_zero.mp h

theorem separating.derivedSeries_le (hd : G.separating)
    (S : Type) [CommRing S] [Algebra K S] (n : ℕ) :
    Subgroup.derivedSeries (G.Point S) n ≤
      ((Hull.incl (Subgroup.derivedSeries (G.Point K) n)).point (R := S)).range := by
  induction n with
  | zero =>
    rw [Subgroup.derivedSeries_zero,Subgroup.derivedSeries_zero]
    intro x _
    apply (Hull.points _ x).mpr
    intro a ha
    have e : a = 0 := hd fun g => (ha g (Subgroup.mem_top _)).trans (map_zero _).symm
    rw [e,map_zero]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_succ]
    exact (Subgroup.commutator_mono ih ih).trans (Hull.commutator_range _ S)

theorem schemeSolvable_iff_ground (hd : G.separating) :
    G.SchemeSolvable ↔ Group.IsSolvable (G.Point K) := by
  rw [Group.isSolvable_def]
  refine ⟨fun ⟨n,h⟩ => ⟨n,h K⟩,fun ⟨n,h⟩ => ⟨n,fun S _ _ => ?_⟩⟩
  have le := hd.derivedSeries_le S n
  rwa [h,Hull.bot_range,le_bot_iff] at le

theorem schemeSolvable_iff_pointwise (hd : G.separating) :
    G.SchemeSolvable ↔ ∀ (S : Type) [CommRing S] [Algebra K S], Group.IsSolvable (G.Point S) := by
  refine ⟨fun ⟨n,h⟩ S _ _ => ⟨n,h S⟩,fun h => (schemeSolvable_iff_ground hd).mpr (h K)⟩

namespace Hom.ClosedImmersion
variable {f : D.Hom G} (hf : f.ClosedImmersion)
include hf

theorem solvable_range_iff (S : Type) [CommRing S] [Algebra K S] :
    Group.IsSolvable (D.Point S) ↔ Group.IsSolvable (f.point (R := S)).range := by
  constructor
  · intro h
    exact Group.isSolvable_of_surjective (f.point (R := S)).rangeRestrict_surjective
  intro h
  exact Group.isSolvable_of_isSolvable_injective (f := (f.point (R := S)).rangeRestrict)
    (fun _ _ he => hf.injective (congrArg Subtype.val he))

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsReduced B]

theorem solvable_iff :
    D.SchemeSolvable ↔ Group.IsSolvable (f.point (R := K)).range := by
  let := hf.finite_type
  exact (schemeSolvable_iff_ground D.separating_of_reduced).trans (hf.solvable_range_iff K)

end Hom.ClosedImmersion
end
end CharTwo.AffineGroup
