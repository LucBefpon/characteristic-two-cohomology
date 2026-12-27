import PhaseTwo.RepTowerTorus

/-! # Composing based quotient data and counting the affine variables -/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}
variable {k : W.P →ₗ[ℤ] V.P} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
variable [IsAlgClosed K]
open Module

theorem compose_projection (hw : WeylInvolution d w) (hv : WeylInvolution d v)
    (p : Projected d w dQ j) (p' : Projected dQ u dR k)
    (hn : ∀ t, w t = -t → v t = -t)
    (hu : ∀ t, j (u t) = v (j t)) :
    Projected d v dR (j.comp k) := by
  refine ⟨p.injective.comp p'.injective,?_,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨b,rfl⟩
      rw [LinearMap.comp_apply,← hu,p'.fixed]
    intro ht
    obtain ⟨b,rfl⟩ := (p.image _).mpr (nested_fixed hw hv hn ht)
    obtain ⟨c,rfl⟩ := (p'.image b).mpr (p.injective ((hu _).trans ht))
    exact ⟨c,rfl⟩
  · exact fun t => (p'.positive _).trans (p.positive _)
  exact fun t ht b => (p'.pair t ht b).trans (p.pair _ ((p'.positive _).mp ht) _)

omit [IsAlgClosed K] in
theorem rank_formula (p : Projected d w dQ j) (h : Anti F w n hs)
    (hw : Function.Involutive w) : r_w w + V.rank = F.rank := by
  have he : π.ker = LinearMap.range j := by
    ext t
    rw [LinearMap.mem_ker,h.kernel,p.image]
  have h₁ : finrank ℤ F.P = F.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have h₂ : finrank ℤ V.P = V.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have h₃ : finrank ℤ (CharTwo.Lattice s) = s := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have hr := π.finrank_range_add_finrank_ker
  rw [he,LinearMap.finrank_range_of_inj p.injective,LinearMap.range_eq_top.mpr hs,
    finrank_top,h₁,h₂,h₃,anti_rank h hw] at hr
  exact hr

theorem size_formula (p : Projected d w dQ j) (h : Anti F w n hs)
    (hw : WeylInvolution d w) (sig : d.Signed) :
    p_w d w + r_w w + (dQ.N + V.rank) = d.N + F.rank := by
  have h₁ := p.count sig
  have h₂ := rank_formula p h hw.involutive
  omega

theorem p_add (p : Projected d w dQ j) (h : WeylInvolution d w)
    (h' : WeylInvolution d v) (sig : d.Signed) (sig' : dQ.Signed)
    (hn : ∀ t, w t = -t → v t = -t)
    (hu : ∀ t, j (u t) = v (j t)) :
    p_w d w + p_w dQ u = p_w d v := by
  have he : (dQ.roots.filter (fun t => u t = t)).image j =
      d.roots.filter (fun t => v t = t) := by
    ext t
    rw [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hb
      exact ⟨(p.positive _).mp hb,by rw [← hu,hf]⟩
    rintro ⟨ht,hv⟩
    obtain ⟨b,rfl⟩ := (p.image _).mpr (nested_fixed h h' hn hv)
    exact ⟨b,Finset.mem_filter.mpr ⟨(p.positive _).mpr ht,p.injective ((hu _).trans hv)⟩,rfl⟩
  have hc := Finset.card_filter_le dQ.roots (fun t => u t = t)
  have he' := p.count sig
  rw [p_w_eq_N_sub_fixed_pos sig' u,p_w_eq_N_sub_fixed_pos sig v,
    ← he,Finset.card_image_of_injective _ p.injective]
  change _ ≤ dQ.N at hc
  omega


end
end PhaseTwo.Slice
