import RatSimultaneous
import RatBridge
import RatPack

/-!
# Comparing simultaneous connecting maps with composition of lifts

At k the ladder on the chosen resolution is an actual homogeneous
endomorphism. Its value on the augmentation determines the first factor,
and its value on a representative of the second factor gives the product.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] {p q i j : ℕ}

def reindex (G : AffineGroup K A) (h : i = j) (x : H G i) : H G j := h ▸ x

namespace Ladder
variable (F : Ladder (unitRep G) (unitRep G) q) [CharP K 2]

def endCycle : (trivialResolution G).model.cycles :=
  ⟨TermsFixed.pack (trivialResolution G) q F.f,
    ((trivialResolution G).model.chain_iff _ _).mpr
      (TermsFixed.pack_chain (trivialResolution G) q F.f F.comm)⟩

theorem endCycle_lifts :
    TermsFixed.Lifts (trivialResolution G) (p := q)
      (F.onCycle (Nat.zero_add q) (base G)) F.endCycle :=
  ⟨TermsFixed.pack_degree (trivialResolution G) q F.f,
   TermsFixed.pack_incl (trivialResolution G) q F.f (Nat.zero_add q)
     ((trivialResolution G).start (generator (Dual.augmentation G)))⟩

theorem product (w : (cochains (unitRep G)).Z p) (e : q+p = j) :
    (cochains (unitRep G)).cls j (F.onCycle ((Nat.add_comm p q).trans e) w) =
      reindex G e (cup G ((cochains (unitRep G)).cls q (F.onCycle (Nat.zero_add q) (base G)))
        ((cochains (unitRep G)).cls p w)) := by
  subst j
  exact (TermsFixed.cup_eq_of_lift (trivialResolution G) (p := q) (q := p) (F.onCycle (Nat.zero_add q) (base G)) w
    (F.onCycle (Nat.add_comm p q) w) F.endCycle F.endCycle_lifts
    (TermsFixed.pack_incl (trivialResolution G) q F.f (Nat.add_comm p q) w.val.val).symm).symm

end Ladder

/-- Every possible calculation with connecting maps gives the cup
calculated using any chain lift. Only the indices p+q and q+p differ. -/
theorem connecting_cup [CharP K 2] {w : H G p} {x : H G q} {y : H G (p+q)}
    (b : (Delta.invZero G).ByConnecting p w q (unitRep G) x y) :
    y = reindex G (Nat.add_comm q p) (cup G x w) := by
  obtain ⟨v, rfl⟩ := (cochains (unitRep G)).onto p w
  obtain ⟨F, hx, hy⟩ := Ladder.simultaneous v b
  exact hy.symm.trans ((F.product v (Nat.add_comm q p)).trans
    (congrArg (fun z => reindex G (Nat.add_comm q p)
      (cup G z ((cochains (unitRep G)).cls p v))) hx))

end CharTwo.RatCoh

#print axioms CharTwo.RatCoh.Ladder.endCycle_lifts
#print axioms CharTwo.RatCoh.connecting_cup
