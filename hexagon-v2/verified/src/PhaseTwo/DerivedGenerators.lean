import PhaseTwo.MinorTranslate
import PhaseTwo.ACTorus

/-!
# Generation of the commutator subgroup by simple root groups

The parameter groups are in the abstract commutator subgroup. Their
span for the two signs of every simple root is normalized by the
torus. Modulo that span the entire group is an image of the torus.
-/
namespace PhaseTwo.Derived
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {p : d.RootGroups}

open scoped commutatorElement

def generators (p : d.RootGroups) : Set (G.Point K) :=
  {g | ∃ (a : F.P) (ha : a ∈ d.roots), a ∈ simpleRoots d.roots ∧
    ∃ t : K, (p.root a ha).plus.u t = g ∨ (p.root a ha).minus.u t = g}

def simpleGroup (p : d.RootGroups) := Subgroup.closure (generators p)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem parameter_mem (u : F.Parameter a) (ha : a ≠ 0) (s : K) :
    u.u s ∈ _root_.commutator (G.Point K) := by
  obtain ⟨t,ht⟩ := CharTwo.Lattice.separate (K := K) ha
  rw [character_zero] at ht
  have h : (character a t : K) - 1 ≠ 0 := sub_ne_zero.mpr (fun he => ht (Units.ext he))
  let x := s / ((character a t : K) - 1)
  have hx : (character a t : K) * x - x = s := by
    rw [← sub_one_mul,show x = _ from rfl,mul_div_cancel₀ _ h]
  have hn : (u.u x)⁻¹ = u.u (-x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← u.add,add_neg_cancel,u.zero]
  have he : ⁅F.T.τ t,u.u x⁆ = u.u s := by
    rw [commutatorElement_def,u.scales,hn,← u.add,← sub_eq_add_neg,hx]
  rw [← he]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem root_mem (r : d.Root a) (ha : a ∈ d.roots) (t : K) :
    r.plus.u t ∈ _root_.commutator (G.Point K) ∧
    r.minus.u t ∈ _root_.commutator (G.Point K) := by
  have h : a ≠ 0 := by
    intro e
    have hp := (d.reflection a ha).1
    rw [e] at hp
    simp [Lattice.pair] at hp
  exact ⟨parameter_mem _ h _,parameter_mem _ (neg_ne_zero.mpr h) _⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem torus_normalizes (p : d.RootGroups) :
    F.T.τ.range ≤ Subgroup.normalizer (simpleGroup p : Set (G.Point K)) := by
  have he (t : TorusPoints K F.rank) (g : G.Point K) (hg : g ∈ simpleGroup p) :
      F.T.τ t * g * (F.T.τ t)⁻¹ ∈ simpleGroup p := by
    change g ∈ (simpleGroup p).comap (MulAut.conj (F.T.τ t)).toMonoidHom
    apply (Subgroup.closure_le _).mpr _ hg
    rintro _ ⟨a,ha,hs,s,rfl|rfl⟩
    · exact Subgroup.subset_closure ⟨a,ha,hs,_,Or.inl ((p.root a ha).plus.scales t s).symm⟩
    · exact Subgroup.subset_closure ⟨a,ha,hs,_,Or.inr ((p.root a ha).minus.scales t s).symm⟩
  rintro _ ⟨t,rfl⟩
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨he t g,fun h => ?_⟩
  simpa only [map_inv,inv_inv,inv_mul_cancel_left,mul_assoc,mul_inv_cancel_left,
    inv_mul_cancel_right,inv_mul_cancel,mul_one] using he t⁻¹ _ h

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem simple_mem (p : d.RootGroups) (ha : a ∈ d.roots)
    (hs : a ∈ simpleRoots d.roots) (t : K) :
    (p.root a ha).plus.u t ∈ simpleGroup p ∧ (p.root a ha).minus.u t ∈ simpleGroup p :=
  ⟨Subgroup.subset_closure ⟨a,ha,hs,t,Or.inl rfl⟩,
    Subgroup.subset_closure ⟨a,ha,hs,t,Or.inr rfl⟩⟩

theorem simple_normal (red : G.Reductive) (p : d.RootGroups) : (simpleGroup p).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff]
  apply LeviCheck.Position.simple_generate red d p _ (torus_normalizes p)
  exact fun _ ha hs t => (simple_mem p ha hs t).imp
    (fun h => Subgroup.le_normalizer h) (fun h => Subgroup.le_normalizer h)

theorem torus_generate (red : G.Reductive) (p : d.RootGroups) :
    F.T.τ.range ⊔ simpleGroup p = ⊤ := by
  apply LeviCheck.Position.simple_generate red d p _ le_sup_left
  have ht : simpleGroup p ≤ F.T.τ.range ⊔ simpleGroup p := le_sup_right
  exact fun _ ha hs t => (simple_mem p ha hs t).imp (fun h => ht h) (fun h => ht h)

theorem simple_eq (red : G.Reductive) (p : d.RootGroups) :
    simpleGroup p = _root_.commutator (G.Point K) := by
  have := simple_normal red p
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr ?_)
  · rintro _ ⟨a,ha,_,s,rfl|rfl⟩
    · exact (root_mem (p.root a ha) ha s).1
    · exact (root_mem (p.root a ha) ha s).2
  let q := QuotientGroup.mk' (simpleGroup p)
  have ht (g : G.Point K) : ∃ t, q g = q (F.T.τ t) := by
    obtain ⟨_,⟨t,rfl⟩,y,hy,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ F.T.τ.range ⊔ simpleGroup p by rw [torus_generate red p]; exact Subgroup.mem_top _)
    exact ⟨t,by rw [map_mul,show q y = 1 from (QuotientGroup.eq_one_iff y).mpr hy,mul_one]⟩
  intro x _ y _
  obtain ⟨t,hx⟩ := ht x
  obtain ⟨s,hy⟩ := ht y
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement,hx,hy]
  exact ((Commute.all t s).map F.T.τ |>.map q).commutator_eq

end
end PhaseTwo.Derived
