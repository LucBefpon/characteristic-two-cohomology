import PhaseTwo.ManuscriptDetectSimple

/-!
# Detection in arbitrary positive characteristic for Corollary 10.3

The argument of `CharTwo.VertexTorusDetects` gives a uniform exponent.
Acting trivially on a submodule and its quotient implies that the p-th
power acts trivially on the extension. A faithful finite-dimensional
representation then bounds the exponent of the entire normal closure.
This bound passes to the Zariski closure by polynomial equations.
-/

noncomputable section
namespace PhaseTwo.ManuscriptDetect

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Torus CharTwo.Symbol
open PhaseTwo.ManuscriptPicard.Unipotent

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 40000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ}
    {π : Action K (G.Point K) V} {T : G.Torus r} {D : Set V}
    {E : Set (Module.Dual K V)} {X : Set (G.Point K)}
    {W : Submodule K V} {p : ℕ}

theorem extension_power (p : ℕ) [CharP K p] (h : Weights.Stable π W) {g : G.Point K}
    (ha : h.restrict g = 1) (hb : factorAction h g = 1) : π (g^p) = 1 := by
  apply LinearMap.ext
  intro x
  have hx : π g x - x ∈ W := by
    rw [← Submodule.Quotient.eq]
    change W.mkQ _ = W.mkQ _
    rw [← factor_mk h,hb,one_apply_eq_self]
  have he : π g (π g x - x) = π g x - x :=
    congrArg Subtype.val (LinearMap.congr_fun ha ⟨_,hx⟩)
  have iterate (n : ℕ) : π (g^n) x = x + (n : K) • (π g x - x) := by
    induction n with
    | zero => rw [pow_zero,map_one,one_apply_eq_self,Nat.cast_zero,zero_smul,add_zero]
    | succ n ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_add,map_smul,he,Nat.cast_succ,
        add_smul,one_smul]
      abel
  rw [iterate,CharP.cast_eq_zero K p,zero_smul,add_zero,one_apply_eq_self]

omit [AddCommGroup V] [Module K V] in
theorem hull_power {H : Subgroup (G.Point K)} {n : ℕ} (h : ∀ x ∈ H, x^n = 1) :
    ∀ x ∈ Hull.closure H, x^n = 1 := by
  intro x hx
  refine Point.ext (AlgHom.ext fun a => ?_)
  have he (g : G.Point K) :
      g.eval ((G.generic^n).eval a - (1 : G.Point A).eval a) =
        (g^n).eval a - (1 : G.Point K).eval a := by
    rw [map_sub,← Point.extend_eval,← Point.extend_eval,map_pow,map_one,extend_generic]
  apply sub_eq_zero.mp
  rw [← he]
  apply hx
  intro y hy
  rw [he,h y hy,sub_self]

variable [Fact p.Prime] [CharP K p] [IsAlgClosed K] [Algebra.FiniteType K A]

namespace Family
variable (h : Family p T X) (adj : T.Adjust)
include h adj

theorem normal_power [IsDomain A] [Module.Finite K V] {g : G.Point K}
    (hg : g ∈ Subgroup.normalClosure X) (reg : Flag.RegularCoefficients π)
    (n : ℕ) (hn : Module.finrank K V ≤ n) : π (g^(p^n : ℕ)) = 1 := by
  induction n generalizing V with
  | zero =>
    let := (Module.finrank_zero_iff (R := K) (M := V)).mp (Nat.eq_zero_of_le_zero hn)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  | succ n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hsub => exact LinearMap.ext fun _ => hsub.elim _ _
    | inr hnt =>
      obtain ⟨W,hw,hne,hs⟩ := simple_subaction π
      let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
      have hq : Module.finrank K (V ⧸ W) ≤ n := by
        have := W.finrank_quotient_add_finrank
        have : 0 < Module.finrank K W := Module.finrank_pos
        omega
      rw [pow_succ,pow_mul]
      exact extension_power p hw (h.normal_acts adj (reg.restrict hw) hs (Subgroup.pow_mem _ hg _))
        (ih (factor_regular reg hw) hq)

theorem normal_exponent [IsDomain A] :
    ∃ n : ℕ, ∀ g ∈ Hull.closure (Subgroup.normalClosure X), g^(p^n : ℕ) = 1 := by
  obtain ⟨W,π,hW,reg,hi⟩ := G.finite_faithful
  refine ⟨Module.finrank K W,hull_power ?_⟩
  intro g hg
  exact hi ((h.normal_power adj hg reg _ le_rfl).trans (map_one π).symm)

theorem eq_one (hs : SmoothConnected G) (rad : Radical p G) {g : G.Point K} (hg : g ∈ X) :
    g = 1 := by
  let := hs.domain p
  let H := Subgroup.normalClosure X
  obtain ⟨n,hn⟩ := h.normal_exponent adj
  have he := rad (Hull.closure H) (Hull.normal H Subgroup.normalClosure_normal)
    (Hull.closed H) (Hull.connected H (normal_connected h.connected h.one))
    (fun x hx => ⟨n,hn x hx⟩)
  have hm := Hull.le H (Subgroup.subset_normalClosure hg)
  rwa [he,Subgroup.mem_bot] at hm

end Family

theorem detects (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (rad : Radical p G) (adj : T.Adjust) : Detects p T := by
  intro X hc h1 hp ha g hg
  exact (show Family p T X from ⟨hc,h1,hp,ha⟩).eq_one adj hs rad hg

end PhaseTwo.ManuscriptDetect
