import CharTwo.VertexTraceOne

/-!
# The exact Cartan pairing on the group

Each root coordinate occurs linearly in the restriction of a translate
of a section of weight 2ρ. Torus projections and a positive triangular
order give generation of the entire polynomial ring. This discharges
the last condition of the Cartier criterion on the cell.
-/

noncomputable section
namespace CharTwo

open MvPolynomial Vertex
set_option autoImplicit false
variable {K A ι : Type} [Field K] [IsAlgClosed K] [CharP K 2]

namespace Polar

theorem generate_of_linear [Fintype ι] {r : ℕ} {a : ι → Lattice r}
    {h : Lattice r →ₗ[ℤ] ℤ} (D : Directions a h) (B : Subalgebra K (Poly ι K))
    (hb : ∀ i, ∃ p ∈ B, p.coeff (Finsupp.single i 1) = 1 ∧ Covariant a (a i) p) :
    B = ⊤ := by
  classical
  let w := order a h
  have step (n : ℕ) (u : ι →₀ ℕ) (hu : degree w u < n) : monomial u 1 ∈ B := by
    induction n generalizing u with
    | zero => exact ((degree_nonneg D.positive u).not_gt hu).elim
    | succ n ih =>
      by_cases hz : u = 0
      · subst u
        exact B.one_mem
      obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hz
      rw [Finsupp.zero_apply] at hi
      obtain ⟨p,hp,hc,hw⟩ := hb i
      have hw' : Covariant a ((↑(1:ℕ) : ℤ) • a i) p := by rw [Nat.cast_one,one_smul];exact hw
      let v := u - Finsupp.single i 1
      have he : Finsupp.single i 1 + v = u :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      rw [← he,degree_add,degree_single,Nat.cast_one,one_mul] at hu
      have hp' : 0 < w i := D.positive i
      have ha := B.mul_mem hp (ih v (by omega))
      have hs : (p - X i ^ 1) * monomial v 1 ∈ B := by
        rw [as_sum (p-X i ^ 1),Finset.sum_mul]
        apply B.sum_mem
        intro b hb'
        have hn : b ≠ Finsupp.single i 1 := by
          intro hbi
          subst b
          apply mem_support_iff.mp hb'
          rw [pow_one,sub_eq_add_neg,CharTwo.neg_eq,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hc,coeff_X,ite_eq_left rfl,
            CharTwo.add_self_eq_zero]
        have ht : degree w b < w i := by
          simpa only [Nat.cast_one,one_mul] using D.lower (hw'.sub_power.support hb') hn
        rw [monomial_mul_monomial,mul_one]
        have hm := B.mul_mem (B.algebraMap_mem ((p-X i ^ 1).coeff b))
          (ih (b+v) (by rw [degree_add];omega))
        change C _ * monomial (b+v) 1 ∈ B at hm
        rwa [C_mul_monomial,mul_one] at hm
      have hh := B.sub_mem ha hs
      rwa [sub_mul,sub_sub_cancel,X_pow_eq_monomial,monomial_mul_monomial,one_mul,he] at hh
  apply eq_top_iff.mpr
  intro p _
  rw [as_sum p]
  apply B.sum_mem
  intro u _
  have hm := B.mul_mem (B.algebraMap_mem (p.coeff u)) (step ((degree w u).toNat+1) u (by omega))
  change C _ * monomial u 1 ∈ B at hm
  rwa [C_mul_monomial,mul_one] at hm

end Polar

namespace AffineGroup.Flag.Data

variable [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem SectionData.chart_full (p : d.SectionData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (B : Subalgebra K (Poly ↥d.roots K))
    (hb : ∀ x ∈ d.inducedSpace d.rootSum, p.parameters.upperChart x ∈ B) : B = ⊤ := by
  obtain ⟨x,_,hx,_,_,he,_⟩ := p.trace_one h hr hc s
  apply Polar.generate_of_linear (hr.directions p.positive)
  intro i
  have hn : p.parameters.E i x ≠ 0 := by
    intro hz
    have := h.kills_generator i x hz
    rw [he] at this
    exact one_ne_zero (by
      have := congrArg G.ε this
      rwa [map_one,map_zero] at this)
  obtain ⟨y,hy,hc',hw⟩ := p.parameters.covariant_axis p.separates hx i hn
  exact ⟨_,hb _ hy,hc',hw⟩

namespace OrdinaryData
variable (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)

include h hc s
theorem cartier_stable : p.CartierStable := fun _ _ _ hx =>
  h.stable hc p.separates s hx

include hr
theorem cartier_section : p.CartierSection := by
  obtain ⟨x,y,hx,hy,he,_,ht⟩ := p.sectionData.trace_one h hr hc s
  exact ⟨x,y,hx,hy,he,ht⟩

theorem full_restrictions : p.restrictions = ⊤ := by
  apply p.sectionData.chart_full h hr hc s
  intro x hx
  exact ⟨p.sectionData.rhoIndex h,x,hx,rfl⟩

theorem cartan_pairing [IsDomain A] (hd : ringKrullDim d.Cartan = d.D) :
    Free.RegularPairing K d.degreePart :=
  p.pairing_on_cell h hc (p.cartier_stable h hc s) (p.cartier_section h hr hc s)
    (fun i => by rw [p.full_restrictions h hr hc s];exact Algebra.mem_top) hd

end OrdinaryData
end AffineGroup.Flag.Data
end CharTwo
