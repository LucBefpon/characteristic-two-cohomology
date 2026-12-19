import CharTwo.LocalReflectionSet
import CharTwo.SymbolCascadeGeometry

/-!
# Opposition from an arbitrary sign-reversing involution

The sign-reversing normalizer action carries each negative root
parameter into the positive Borel. Comparing with the chosen longest
element identifies their actions on the entire character lattice.
-/

namespace CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice Point
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {w : Module.End ℤ F.P} {n : G.Point K}

theorem Implements.inv_of_involution (h : F.Implements n w) (hw : Function.Involutive w) :
    F.Implements n⁻¹ w := by
  intro t
  obtain ⟨u,hu,he⟩ := h t
  obtain ⟨v,hv,hf⟩ := h u
  have ht : v = t := by
    have hh (a : F.P) : character a v = character a t := by
      rw [← hf,← he,hw]
    have hc (u : TorusPoints K F.rank) (i : Fin F.rank) :
        character (Pi.single i 1) u = u i := by
      rw [character,Finset.prod_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same,zpow_one]
      intro j _ hj
      rw [Pi.single_eq_of_ne hj,zpow_zero]
    exact funext fun i => by rw [← hc v i,← hc t i,hh]
  refine ⟨u,?_,he⟩
  rw [← ht,← hv,inv_inv,← mul_assoc n,mul_inv_cancel_left,mul_inv_cancel_right]

namespace Data.RootGroups.RootSpaces
variable [Infinite K] [CharP K 2] (h : p.RootSpaces)
include h

theorem turn_negative (hn : F.Implements n w) (hw : Function.Involutive w)
    (hs : ∀ a ∈ d.roots, -w a ∈ d.roots) {g : G.Point K} (hg : g ∈ F.Uminus) :
    n⁻¹*g*n ∈ F.U := by
  apply unipotents_conj hg
  let M := F.plus.toSubmonoid.comap (MulAut.conj n⁻¹).toMonoidHom
  have hm : g ∈ M := by
    refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.lower hg)
    rintro _ ⟨a,ha,x,rfl⟩
    change n⁻¹ * (p.root a ha).minus.u x * n⁻¹⁻¹ ∈ F.plus
    let q := (p.root _ ha).minus
    have hp : 0 < d.height (w (-a)) := by rw [map_neg];exact h.support.positive _ (hs _ ha)
    have hz : w (-a) ≠ 0 := by
      intro e
      rw [e,d.height_zero] at hp
      exact lt_irrefl _ hp
    have he := (q.moved_scaled _ (hn.inv_of_involution hw)).into F.plus h.support hz (by
      intro j hj
      apply h.positive_generated
      change 0 < Lattice.pair _ d.twiceRho
      rw [smul_pair]
      exact mul_pos (by omega) hp) x
    rwa [q.moved_at] at he
  change n⁻¹*g*n⁻¹⁻¹ ∈ F.plus at hm
  rwa [inv_inv] at hm

theorem longest_of_signs (hd : F.DenseProduct) (hn : w ∈ F.normalizerMaps)
    (hw : Function.Involutive w) (hs : ∀ a ∈ d.roots, -w a ∈ d.roots) :
    w = d.w₀.toLinearMap := by
  obtain ⟨n,hn⟩ := hn
  obtain ⟨z,hu,hz⟩ := d.longest
  have ht : F.Implements (z*n) (d.w₀.toLinearMap * w) := Implements.mul hz hn
  have hm : ∀ u ∈ F.U, (z*n)⁻¹*u*(z*n) ∈ F.U := by
    intro u h'
    have he := h.turn_negative hn hw hs (unipotents_conj h' ((hu u).mp h'.1))
    rw [mul_inv_rev]
    simpa only [mul_assoc] using he
  have hi : Function.Injective (d.w₀.toLinearMap * w) :=
    fun _ _ he => hw.injective (d.w₀.injective he)
  apply LinearMap.ext
  intro x
  have he := ht.fixes_all hi hd (p.contracts h.support.positive) hm (w x)
  rw [mul_apply_eq_comp,hw] at he
  exact he.symm

end Data.RootGroups.RootSpaces
end
end CharTwo.AffineGroup.Flag
