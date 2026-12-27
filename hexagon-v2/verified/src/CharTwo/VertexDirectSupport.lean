import CharTwo.VertexDirectRemainder

/-!
# Every ordinary Ext class has finite internal support

For a finite homogeneous presentation lift the values on the free
generators through the injective resolution. They restrict to a cocycle
one degree lower on the relations. After removing the finite set of
shifts supplied by induction, this lower cocycle is a boundary. Extend
its primitive by injectivity and subtract its differential. The resulting
map descends from the free module because it vanishes on the relations.
-/
namespace CharTwo.Canonical.Direct.Presentation
noncomputable section
set_option autoImplicit false
variable {K R M : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] {U : IndexedAlgebra K R ℤ} {L : Internal U}
    (P : Presentation L M) {n : ℕ}

theorem lift_generators (z : M →ₗ[R] I K R (n+1))
    (hz : ∀ x, differential K R (n+1) (z x) = 0) :
    ∃ y : P.index → I K R n, ∀ i, differential K R n (y i) = z (P.vector i) := by
  have h (i : P.index) : z (P.vector i) ∈ (differential K R n).range := by
    rw [Canonical.exact,LinearMap.mem_ker]
    exact hz _
  choose y hy using fun i => LinearMap.mem_range.mp (h i)
  exact ⟨y,hy⟩

omit [CharP K 2] in
theorem restrict_cycle {z : M →ₗ[R] I K R (n+1)} {y : P.index → I K R n}
    (hy : ∀ i, differential K R n (y i) = z (P.vector i)) (r : P.relations) :
    differential K R n (Fintype.linearCombination R y r.val) = 0 := by
  rw [Fintype.linearCombination_apply,map_sum]
  have he : z (Fintype.linearCombination R P.vector r.val) = 0 :=
    (congrArg z (show P.form r.val = 0 from r.property)).trans (map_zero z)
  rw [Fintype.linearCombination_apply,map_sum] at he
  refine (Finset.sum_congr rfl fun i _ => ?_).trans he
  rw [map_smul,map_smul,hy]

omit [CharP K 2] in
theorem extend_primitive (b : P.relations →ₗ[R] I K R n) (hb : n = 0 → b = 0) :
    ∃ B : (P.index → R) →ₗ[R] I K R n, B.comp P.relations.subtype = b := by
  cases n with
  | zero => exact ⟨0,(hb rfl).symm⟩
  | succ n => exact injective K R n P.relations.subtype P.relations.subtype_injective b

theorem remove_shifts (z : M →ₗ[R] I K R (n+2)) (y : P.index → I K R (n+1))
    (hy : ∀ i, differential K R (n+1) (y i) = z (P.vector i)) (S : Finset ℤ)
    (B : (P.index → R) →ₗ[R] I K R n)
    (hb : ∀ r : P.relations, P.cut S y r.val = differential K R n (B r.val)) :
    ∃ b : M →ₗ[R] I K R (n+1), ∀ i, remainder L (n+2) S (P.weight i) (z (P.vector i)) =
      differential K R (n+1) (b (P.vector i)) := by
  classical
  let u := P.cut S y - (differential K R n).comp B
  obtain ⟨b,he⟩ := P.descend u (fun r => sub_eq_zero.mpr (hb r))
  refine ⟨b,fun i => ?_⟩
  have hi := he (Pi.single i 1)
  rw [form,single] at hi
  rw [hi,←hy,remainder_d]
  unfold u
  rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,square,sub_zero,P.cut_single]

variable [IsNoetherianRing R]

theorem finite_support (L : Internal U) (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module R M] (P : Presentation L M)
      (z : M →ₗ[R] I K R (n+1)), (∀ x, differential K R (n+1) (z x) = 0) →
      ∃ (S : Finset ℤ) (b : M →ₗ[R] I K R n), (n = 0 → b = 0) ∧
        ∀ i, remainder L (n+1) S (P.weight i) (z (P.vector i)) =
          differential K R n (b (P.vector i)) := by
  induction n with
  | zero =>
    intro M _ _ P z hz
    obtain ⟨y,hy⟩ := P.lift_generators z hz
    obtain ⟨S,hS⟩ := P.initial_remainder y
    refine ⟨S,0,fun _ => rfl,fun i => ?_⟩
    rw [←hy,remainder_d,hS]
    rfl
  | succ n ih =>
    intro M _ _ P z hz
    obtain ⟨y,hy⟩ := P.lift_generators z hz
    obtain ⟨Q,hQ⟩ := P.next
    let u := (Fintype.linearCombination R y).comp P.relations.subtype
    obtain ⟨S,b,hb,he⟩ := ih Q u (P.restrict_cycle hy)
    obtain ⟨B,hB⟩ := P.extend_primitive b hb
    have h : (P.cut S y).comp P.relations.subtype = (differential K R n).comp b := by
      apply Q.ext
      intro i
      exact (P.cut_pure S y (hQ i)).trans (he i)
    rw [←hB] at h
    obtain ⟨a,ha⟩ := P.remove_shifts z y hy S B (fun r => LinearMap.congr_fun h r)
    exact ⟨S,a,fun e => False.elim (Nat.succ_ne_zero n e),ha⟩

end
end CharTwo.Canonical.Direct.Presentation
