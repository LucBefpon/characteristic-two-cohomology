import EveCartierGauss

/-!
# From simple strings to the lowest weight line

A linear map vanishing on the B-orbit of x vanishes on the G-orbit.
We apply this to the lower weight projections. This uses generation of
G by the torus and the two signs of the simple root groups. No assertion
about generation of the unipotent radical by simple roots is needed.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem borel_induction (red : G.Reductive) (p : d.RootGroups) (P : G.Point K → Prop)
    (h₁ : P 1) (hb : ∀ {b}, b ∈ F.plus → ∀ g, P g → P (g*b))
    (hn : ∀ α (ha : α ∈ d.roots), α ∈ simpleRoots d.roots →
      ∀ g, P g → P (g*(p.root α ha).n)) (g : G.Point K) : P g := by
  let H : Subgroup (G.Point K) :=
    { carrier := {t | ∀ x, P x → P (x*t) ∧ P (x*t⁻¹)}
      one_mem' := fun x hx => by rw [inv_one,mul_one]; exact ⟨hx,hx⟩
      mul_mem' := by
        intro a b ha hb' x hx
        rw [← mul_assoc,mul_inv_rev,← mul_assoc]
        exact ⟨(hb' _ (ha _ hx).1).1,(ha _ (hb' _ hx).2).2⟩
      inv_mem' := fun ht x hx => by rw [inv_inv]; exact (ht _ hx).symm }
  have hB : F.plus ≤ H :=
    fun _ hu x hx => ⟨hb hu x hx,hb (F.plus.inv_mem hu) x hx⟩
  have ht : F.T.τ.range ≤ H := F.torus_plus.trans hB
  have hall : H = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p H ht
    intro α ha hα t
    let r := p.root α ha
    have hp (s : K) : r.plus.u s ∈ H := hB (r.positive s).1
    refine ⟨hp t,?_⟩
    by_cases hz : t = 0
    · rw [hz,r.minus.zero]; exact H.one_mem
    have hr : r.n ∈ H := by
      intro x hx
      rw [r.inv]
      exact ⟨hn α ha hα x hx,hn α ha hα x hx⟩
    change r.minus.u (↑(Units.mk0 t hz) : K) ∈ H
    rw [r.gauss]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hp _) hr) (ht ⟨_,rfl⟩)) (hp _)
  have hg : g ∈ H := by rw [hall]; exact Subgroup.mem_top _
  simpa only [one_mul] using (hg 1 h₁).1

variable {x : A}

theorem orbit_vanish (red : G.Reductive) (p : d.RootGroups)
    (hx : x ∈ d.weights.eig G.regularL (-d.rootSum))
    (he : ∀ α ∈ simpleRoots d.roots, ∀ r : d.Root α, ∃ y : A,
      ∀ t : K, G.regularL (r.plus.u t) x = x + t^2 • y)
    (l : A →ₗ[K] A) (hl : ∀ b ∈ F.plus, l (G.regularL b x) = 0)
    (g : G.Point K) : l (G.regularL g x) = 0 := by
  let P (k : G.Point K) := ∀ b ∈ F.plus, l (G.regularL (k*b) x) = 0
  suffices P g by simpa only [mul_one] using this 1 F.plus.one_mem
  apply borel_induction red p P _ _ _ g
  · intro b hb
    rw [one_mul,hl b hb]
  · intro b hb k hk u hu
    rw [mul_assoc]
    exact hk _ (F.plus.mul_mem hb hu)
  intro α ha hα k hk b hb
  let r := p.root α ha
  obtain ⟨y,hy⟩ := he α hα r
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨hn₁,hn₂⟩ := root_coefficient r ha (pair_sum_roots_simple rank.support hd hα) hx hy
  obtain ⟨s,z,hz,h⟩ := simple_right red p ha hα (F.plus.inv_mem hb)
  have h₁ : r.n * b = z⁻¹ * (r.n * r.plus.u s) := by
    have h' := congrArg Inv.inv h
    rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,r.inv,parameter_inv] at h'
    exact h'
  have hz' := F.plus.inv_mem hz
  have hx' : l (G.regularL (k*z⁻¹) x) = 0 := hk _ hz'
  have hy' : l (G.regularL (k*z⁻¹) y) = 0 := by
    have h₂ := hk _ (F.plus.mul_mem hz' (r.positive 1).1)
    rw [← mul_assoc,map_mul G.regularL (k*z⁻¹),mul_apply_eq_comp,hy,one_pow,
      one_smul,map_add,map_add,hx',zero_add] at h₂
    exact h₂
  rw [mul_assoc,h₁,← mul_assoc,map_mul G.regularL (k*z⁻¹),mul_apply_eq_comp,
    map_mul G.regularL r.n,mul_apply_eq_comp,hy,map_add,map_smul,hn₁,hn₂,map_add,map_smul,
    map_add,map_smul,hx',hy',smul_zero,add_zero]

theorem quotient_lowest (red : G.Reductive) (p : d.RootGroups) (hne : x ≠ 0)
    (hx : x ∈ d.weights.eig G.regularL (-d.rootSum))
    (he : ∀ α ∈ simpleRoots d.roots, ∀ r : d.Root α, ∃ y : A,
      ∀ t : K, G.regularL (r.plus.u t) x = x + t^2 • y) :
    ∀ u ∈ F.Uminus, G.regularL u x = x := by
  intro u hu
  apply sub_eq_zero.mp
  apply d.regular_split.zero_of_proj
  intro j
  rcases lt_or_ge (d.height j) (d.height (-d.rootSum)) with hj|hj
  · have hn : j ≠ -d.rootSum := fun e => hj.ne (congrArg d.height e)
    have hz := orbit_vanish red p hx he (d.regular_split.proj j)
      (fun b hb => (plus_lowest red hx hne hb).2 j hn hj.le) u
    rw [map_sub,hz,d.regular_split.proj_other hn hx,sub_zero]
  exact (d.orderSectionData red).big.down u hu _ x hx j hj

#print axioms borel_induction
#print axioms orbit_vanish
#print axioms quotient_lowest
end EveCartier
end
