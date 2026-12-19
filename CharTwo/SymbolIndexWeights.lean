import CharTwo.Height
import CharTwo.Untwist

/-!
# Rational height and the inverse scalar twist

The height filtration has the required largest-submodule property
for the full rational action. Untwisting halves the weight of every
nonzero weight vector, and the corresponding height cutoff is halved.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B V : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

section
variable [Infinite K]

/-- Largest rational submodule with the stated bound on all its weights.
Stability is tested on every linear functional of the coordinate algebra. -/
theorem W_greatest (hd : G.separating) (ρ : G.Representation V) (m : ℤ) :
    IsGreatest {S : Submodule K V |
      (∀ u : G.Dual, ∀ x ∈ S, ρ.action u x ∈ S) ∧
      (∀ i : F.P, ∀ x ∈ S, x ∈ d.weight ρ i → x ≠ 0 → d.height i ≤ m)} (d.W ρ m) :=
  ⟨⟨fun u _ hx => d.W_rational ρ hd hx u,fun _ _ hx => d.W_weight ρ hx⟩,
    fun _ hs => d.W_maximal ρ (fun g => hs.1 (G.pointDual g)) hs.2⟩

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (X : G.AlgebraAction B)
    (s : G.Smooth) (hf : Representation.FactorsFrobenius X.rep)

theorem untwist_eig (x : B) (i : F.P) :
    Untwist.of K B x ∈ d.weight (X.untwist s hf).rep i ↔ x ∈ d.weight X.rep (i+i) := by
  rw [weight,weight,d.eig_iff,d.eig_iff]
  apply forall_congr'
  intro t
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep,X.untwist_weight,character_add,Units.val_mul,sq]

theorem untwist_val_eig (x : Untwist K B) (i : F.P) :
    x ∈ d.weight (X.untwist s hf).rep i ↔ Untwist.val x ∈ d.weight X.rep (i+i) :=
  d.untwist_eig X s hf (Untwist.val x) i

theorem untwist_weight_space (i : F.P) :
    d.weight (X.untwist s hf).rep i = Untwist.sub (d.weight X.rep (i+i)) :=
  Submodule.ext fun x => d.untwist_val_eig X s hf x i

include s hf in
theorem even_weight {x : B} {i : F.P} (hx : x ∈ d.weight X.rep i) (hn : x ≠ 0) :
    ∃ j : F.P, i = j+j := by
  by_contra! he
  let t := d.split (X.untwist s hf).rep
  let u := d.split X.rep
  let z := Untwist.of K B x
  let f := (Untwist.of K B).symm
  have hz : (∑ j ∈ t.support z, f (t.proj j z)) = x := by
    rw [← map_sum,t.sum_proj]
    exact (Untwist.of K B).symm_apply_apply x
  apply hn
  calc
    x = u.proj i x := (u.proj_same hx).symm
    _ = ∑ j ∈ t.support z, u.proj i (f (t.proj j z)) := by rw [← map_sum,hz]
    _ = 0 := Finset.sum_eq_zero fun j _ => u.proj_other (he j)
      ((d.untwist_val_eig X s hf _ j).mp (t.weight_proj j z))

theorem untwist_height (m : ℤ) :
    d.W (X.untwist s hf).rep m = Untwist.sub (d.W X.rep (2*m)) := by
  let Y := X.untwist s hf
  let M : Submodule K B := {
    carrier := {x | Untwist.of K B x ∈ d.W Y.rep m}
    zero_mem' := by rw [Set.mem_ofPred_eq,map_zero]; exact Submodule.zero_mem _
    add_mem' := fun {x y} hx hy => by
      rw [Set.mem_ofPred_eq,map_add]
      exact Submodule.add_mem _ hx hy
    smul_mem' := fun c x hx => by
      obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
      rw [Set.mem_ofPred_eq,← Untwist.smul_of]
      exact Submodule.smul_mem _ _ hx }
  apply le_antisymm
  · have hle : M ≤ d.W X.rep (2*m) := by
      apply d.W_maximal X.rep
      · intro g x hx
        rw [X.act_rep]
        change Untwist.of K B _ ∈ d.W Y.rep m
        have hh := d.W_act Y (x := Untwist.of K B x) hx g
        rw [X.untwist_act,Untwist.val_of] at hh
        exact hh
      intro i x hx hw hn
      obtain ⟨j,rfl⟩ := d.even_weight X s hf hw hn
      have hz := d.W_weight Y.rep (x := Untwist.of K B x) hx
        ((d.untwist_eig X s hf x j).mpr hw) ((Untwist.of K B).map_ne_zero_iff.mpr hn)
      rw [d.height_add]
      omega
    exact fun x hx => hle (show Untwist.val x ∈ M from hx)
  apply d.W_maximal Y.rep
  · intro g x hx
    rw [Y.act_rep,X.untwist_act,Untwist.mem_sub,Untwist.val_of]
    exact d.W_act X hx g
  intro i x hx hw hn
  have hz := d.W_weight X.rep (x := Untwist.val x) hx
    ((d.untwist_val_eig X s hf x i).mp hw) ((Untwist.of K B).symm.map_ne_zero_iff.mpr hn)
  rw [d.height_add] at hz
  omega

end
end CharTwo.AffineGroup.Flag.Data
