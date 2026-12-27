import PhaseTwo.ManuscriptMinusculeSum

/-!
# The coefficient on each monomial of minimum degree is one
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open Polynomial Finset
variable (u : ↥d.roots → K) {s t : Finset ↥d.roots} {i : ↥d.roots} {n : ℕ}

omit [Algebra.FiniteType K A] in
theorem coeff_eq (hp : Pinned p) (hm : IsMinuscule d lam)
    (hμ : μ ∈ weylOrbit d lam) (hν : ν ∈ weylOrbit d lam)
    {l : List ↥d.roots} (hl : l.Nodup) (h : Minimum d μ ν n) :
    (series u ν l μ).coeff n = terms u l.toFinset μ ν n := by
  induction l generalizing n μ with
  | nil =>
    rw [List.toFinset_nil,terms_empty]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hne := mt List.mem_toFinset.mp hi
    rw [List.toFinset_cons]
    cases n with
    | zero => rw [coeff_zero,terms_insert_zero u hne,ih hμ hl h]
    | succ n =>
      rw [coeff_step,terms_insert u hne,ih hμ hl h]
      split_ifs with he
      · have hw := apply_mem_weylOrbit d hμ (d.reflection_mem _ i.property)
        rw [d.reflection_apply,he,one_smul] at hw
        rw [ih hw hl (h.tail i)]
      rw [terms_drop u hp hm hμ hν h he,mul_zero]

theorem value (hp : Pinned p) (hm : IsMinuscule d lam) :
    G.model.atVector (∑ i : ↥d.roots, u i • (p.root i.val i.property).minus.vector)
      (initialForm hp.red F d (cascade p) (dominant hm)) =
    terms u univ lam (d.w₀ lam) (d.degree lam).toNat := by
  let l := (univ : Finset ↥d.roots).toList
  have h : l.Nodup := nodup_toList _
  have he : l.toFinset = univ := toList_toFinset _
  have hh := (initial hp hm u l).2.symm.trans
    (coeff_eq u hp hm (mem_weylOrbit_self _ _) (target hp hm) h (minimum hp hm))
  rw [velocity,← List.sum_toFinset _ h,he] at hh
  exact hh

end
end PhaseTwo.ManuscriptMinuscule
