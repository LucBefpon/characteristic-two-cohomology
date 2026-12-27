import PhaseTwo.DerivedTorus
import PhaseTwo.DerivedCoverConnected
import PhaseTwo.DerivedCoverDef

/-!
# Surjectivity on identity components

A reductive group over an algebraically closed field has no
nontrivial finite image even as an abstract group. Apply this
to its action on cosets of the projected identity component.
-/
namespace PhaseTwo.Cover
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open _root_.PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    {G : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C} {W : AffineGroup K D}
    {π : Y.Hom G} {ρ : Z.Hom G} {p : W.Hom Y} {q : W.Hom Z}

variable [IsAlgClosed K]

theorem parameter_zero {F : G.Flag} {a : F.P} (u : F.Parameter a) (ha : a ≠ 0)
    {M : Type} [Group M] (f : G.Point K →* M)
    (ht : F.T.τ.range ≤ f.ker) (s : K) : f (u.u s) = 1 := by
  obtain ⟨t,ht'⟩ := CharTwo.Lattice.separate (K := K) ha
  rw [character_zero] at ht'
  have h : (character a t : K) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ht' (Units.ext h))
  have he : f (F.T.τ t) = 1 := ht ⟨t,rfl⟩
  let x := s / ((character a t : K) - 1)
  have hx : (character a t : K) * x = s + x := by
    rw [← sub_eq_iff_eq_add,← sub_one_mul]
    exact mul_div_cancel₀ _ h
  have e := congrArg f (u.scales t x)
  rw [map_mul,map_mul,map_inv,he,one_mul,inv_one,mul_one,hx,u.add,map_mul] at e
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

theorem no_finite [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive) :
    NoFiniteImage (G.Point K) := by
  intro M _ _ f x
  let := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let t := rank.rootGroups hd
  have ht : F.T.τ.range ≤ f.ker := by
    rintro _ ⟨s,rfl⟩
    choose c hc using fun i => roots_units (s i) (Nat.card_pos (α := M))
    have hs : s = c ^ Nat.card M := funext fun i => (hc i).symm
    rw [hs,map_pow,MonoidHom.mem_ker,map_pow]
    exact pow_card_eq_one'
  have he : f.ker = ⊤ := by
    apply LeviCheck.Position.simple_generate red d t _ ht
    intro a ha _ z
    have h : a ≠ 0 := by
      intro e
      have hp := (d.reflection a ha).1
      rw [e] at hp
      simp [Lattice.pair] at hp
    exact ⟨parameter_zero _ h f ht z,parameter_zero _ (neg_ne_zero.mpr h) f ht z⟩
  exact (MonoidHom.mem_ker.mp (show x ∈ f.ker by rw [he]; exact Subgroup.mem_top _))

omit [IsAlgClosed K] in
theorem no_finite_index {M : Type} [Group M] (hn : NoFiniteImage M) (H : Subgroup M)
    [Finite (M ⧸ H)] : H = ⊤ := by
  apply top_unique
  intro x _
  let q : M → M ⧸ H := QuotientGroup.mk
  have he : q (x * 1) = q 1 :=
    congrArg (fun σ : Equiv.Perm (M ⧸ H) => σ (q 1)) (hn _ (MulAction.toPermHom M _) x)
  rw [mul_one] at he
  simpa only [inv_one,one_mul] using
    ((QuotientGroup.eq (s := H) (a := 1) (b := x)).mp he.symm)

theorem neutral_surjective [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (red : G.Reductive) (H : Subgroup (Y.Point K)) (hH : Y.Closed (H : Set (Y.Point K)))
    (f : Y.Hom G) (hs : ∀ x : G.Point K, ∃ y ∈ H, f.point y = x) :
    Function.Surjective ((f.comp (Hull.incl (neutral H))).point (R := K)) := by
  let T := (f.comp (Hull.incl (neutral H))).point (R := K)
  let P := T.range
  let r : G.Point K → G.Point K ⧸ P := QuotientGroup.mk
  obtain ⟨n,g,_,hc⟩ := closed_finite_cosets hH
  have hr : Function.Surjective fun i => r (f.point (g i)) := by
    intro w
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨y,hy,rfl⟩ := hs x
    obtain ⟨i,z,hz,rfl⟩ := hc y hy
    have h : f.point z ∈ P := ⟨Hull.member _ hz,rfl⟩
    rw [map_mul]
    exact ⟨i,(QuotientGroup.mk_mul_of_mem (f.point (g i)) h).symm⟩
  let := Finite.of_surjective _ hr
  exact MonoidHom.range_eq_top.mp (no_finite_index (no_finite red) P)

end
end PhaseTwo.Cover
