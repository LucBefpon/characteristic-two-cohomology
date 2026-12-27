import PhaseTwo.RepDTorus
import PhaseTwo.RepTowerIso
import CharTwo.SymbolTorusRegular

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

variable {r : ℕ} {T : H.Torus r}
variable [Infinite K]

theorem torus_lift_pull (s : L.SplitMap r)
    (hs : ∀ t, π.point (s.hom K t) = T.τ t) (a : A) :
    s.pull (π.pull a) = T.splitMap.pull a := by
  apply SplitMap.laurent_ext
  intro t
  rw [← s.hom_eval,← T.splitMap.hom_eval,T.splitMap_ground,← hs]
  rfl

theorem torus_lift_closed (s : L.SplitMap r)
    (hs : ∀ t, π.point (s.hom K t) = T.τ t) : s.ClosedImmersion := by
  apply SplitMap.closed_of_surjective
  intro b
  obtain ⟨a,rfl⟩ := T.splitMap_closed.surjective b
  exact ⟨_,torus_lift_pull s hs a⟩

theorem torus_lift_eval (s : L.SplitMap r)
    (hs : ∀ t, π.point (s.hom K t) = T.τ t) (t : Fin r → Rˣ) :
    π.point (s.hom R t) = T.splitMap.hom R t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change (s.hom R t).eval (π.pull a) = _
  rw [s.hom_eval,torus_lift_pull s hs,T.splitMap.hom_eval]

omit [Infinite K] in
theorem commute_range {l : ℕ} (U : L.Torus l)
    {x y : L.Point K} (hx : x ∈ U.τ.range) (hy : y ∈ U.τ.range) : Commute x y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact (show U.τ a * U.τ b = U.τ b * U.τ a by rw [← map_mul,← map_mul,mul_comm])

section Maximal
omit [Infinite K]
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem torus_lift_maximal (redH : H.Reductive) (hπ : CentralIsogeny π)
    (hT : T.Maximal) (V : L.Torus r)
    (hs : ∀ t, π.point (V.τ t) = T.τ t) : V.Maximal := by
  intro l U hU
  refine le_antisymm ?_ hU
  intro x hx
  let C := (π.point (R := K)).ker
  let : Finite C := hπ.ker_finite
  obtain ⟨y,hy,rfl⟩ := U.pow_surjective (Nat.card_pos (α := C)) hx
  have hm : π.point y ∈ T.τ.range := by
    apply fixed_maximal redH hT
    intro t
    rw [← hs,← map_mul,← map_mul]
    exact congrArg π.point (commute_range U hy (hU ⟨t,rfl⟩)).eq
  obtain ⟨t,ht⟩ := hm
  have hc : y * (V.τ t)⁻¹ ∈ C := MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,hs,ht,mul_inv_cancel])
  have he : (y * (V.τ t)⁻¹) ^ Nat.card C = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hc⟩ : C)))
  have hb := (commute_range U hy (hU ⟨t,rfl⟩)).inv_right
  rw [hb.mul_pow,inv_pow,mul_inv_eq_one] at he
  rw [he]
  exact V.τ.range.pow_mem ⟨t,rfl⟩ _

variable [Algebra.FiniteType K B]

theorem split_kernel (redL : L.Reductive) (redH : H.Reductive) (hπ : CentralIsogeny π)
    (hT : T.Maximal) (s : L.SplitMap r) (hs : ∀ t, π.point (s.hom K t) = T.τ t)
    {x : L.Point R} (hx : π.point x = 1) : x = 1 := by
  have hc := torus_lift_closed s hs
  have hm : hc.torus.Maximal := torus_lift_maximal redH hπ hT hc.torus hs
  have he := centralizer_torus redL hm (x := x)
    (fun t => (Subgroup.mem_center_iff.mp (hπ.central R x hx) _).symm)
  rw [hc.recover] at he
  obtain ⟨t,rfl⟩ := he
  rw [torus_lift_eval s hs] at hx
  have ht : t = 1 := T.splitMap_closed.1 R (hx.trans (map_one _).symm)
  rw [ht,map_one]

theorem split_isogeny (redL : L.Reductive) (redH : H.Reductive) (hπ : CentralIsogeny π)
    (hT : T.Maximal) (s : L.SplitMap r) (hs : ∀ t, π.point (s.hom K t) = T.τ t) :
    ∃ e : L.Isomorphism H, e.hom = π := by
  have hr : (Hom.id L).pull.range = π.pull.range := by
    apply le_antisymm
    · intro a _
      apply (hπ.rightInvariants_eq a).mpr
      intro R _ _ x c h
      rw [split_kernel redL redH hπ hT s hs h,mul_one]
    exact fun a _ => ⟨a,rfl⟩
  obtain ⟨e,he⟩ := tower_iso (Hom.id L) π (fun _ _ h => h) hπ.pull_injective hr
  exact ⟨e,he⟩

end Maximal

end PhaseTwo.Rep
