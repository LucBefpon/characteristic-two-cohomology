import PhaseTwo.ManuscriptOppositionFixed

/-!
# The two contracted products are opposite Borels

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

variable [IsAlgClosed K] [Algebra.FiniteType K A] {p : ℕ} [Fact p.Prime] [CharP K p]
    (T : G.Torus r) {D : Set V} {η : Lattice r}

theorem half_borel (s : T.testWeights.Split π) (h : Criteria p T)
    (hr : T.RegularLine η) (ho : T.Orders s η) (hd : LineOrbit π D) : G.Borel (T.half η) := by
  let := h.group.domain p
  obtain ⟨B,hB,hp⟩ := (half_solvable p T η).in_borel
  have hv := cell_directions T h.self hr h.group.smooth G.separating_of_reduced
  have hdens (a : A) : (∀ x ∈ T.cell η, x.eval a = 0) ↔ ∀ x ∈ (⊤ : Subgroup (G.Point K)), x.eval a = 0 :=
    ⟨fun hz x _ => by rw [PhaseTwo.Manuscript.Forms.dense hv hz,map_zero],
      fun hz x _ => hz x (Subgroup.mem_top _)⟩
  have hle : B ≤ T.half η := by
    intro g hg
    obtain ⟨_,⟨p,hp',q,hq,rfl⟩,_,⟨x,hx,y,hy,rfl⟩,he⟩ := (T.cell_parametrized η).translate
      (h.group.connected K) hdens (show g ∈ (⊤ : Subgroup (G.Point K)) from Subgroup.mem_top _)
    dsimp only at he
    have heq : p⁻¹*g*x = q*y⁻¹ := by
      rw [mul_assoc,← mul_left_inj y,inv_mul_cancel_right,mul_assoc,mul_assoc,← he,
        inv_mul_cancel_left]
    have hm : p⁻¹*g*x ∈ B := B.mul_mem (B.mul_mem (B.inv_mem (hp hp')) hg) (hp hx)
    have hn : p⁻¹*g*x ∈ T.half (-η) := by
      rw [heq]
      exact (T.half (-η)).mul_mem hq ((T.half (-η)).inv_mem hy)
    have ht := negative_in_torus T s h hr ho hB hp hd hm hn
    exact ((T.half η).mul_mem_cancel_left ((T.half η).inv_mem hp')).mp
      (((T.half η).mul_mem_cancel_right hx).mp (T.torus_half η ht))
  rwa [show T.half η = B from le_antisymm hp hle]

theorem opposite_pair (h : Criteria p T) :
    ∃ B C : Subgroup (G.Point K), G.Borel B ∧ G.Borel C ∧ B ⊓ C = T.τ.range := by
  let := h.group.domain p
  obtain ⟨W,_,_,ρ,D,hD⟩ := G.lineOrbit_exists
  let := hD.finite
  let s := T.split_regular hD.regular
  obtain ⟨η,hr,ho⟩ := regular_line_exists T s
  exact ⟨_,_,half_borel T s h hr ho hD,
    half_borel T s h (T.reverse_regular hr) (T.reverse_orders s ho) hD,
    T.half_intersection η⟩

theorem flag_exists (ht : T.Maximal) (h : Criteria p T) :
    Nonempty G.Flag := by
  obtain ⟨B,C,hB,hC,he⟩ := opposite_pair T h
  exact ⟨⟨r,T,ht,B,C,hB,hC,he⟩⟩

end
end PhaseTwo.ManuscriptOpposition
