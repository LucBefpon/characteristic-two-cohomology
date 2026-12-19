import CharTwo.VertexTorusAdjust
import CharTwo.VertexTorusDetects
import CharTwo.LocalTorusDecompose

/-!
# The structure of a maximal torus

In an arbitrary connected reductive affine group over an algebraically
closed field of characteristic two, maximal tori are self-centralizing
on the Lie algebra. Borels through one such torus are conjugate by the
normalizer, and their common unipotent locus has no nontrivial
connected subset through the identity.
-/

noncomputable section
namespace CharTwo.AffineGroup.Torus

set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

theorem central_top : T.central ⊤ =
    neutral (Subgroup.centralizer (T.τ.range : Set (G.Point K))) := by
  rw [central,top_inf_eq]

theorem central_normalized {g : G.Point K}
    (hg : ∀ t, t ∈ T.τ.range ↔ g⁻¹*t*g ∈ T.τ.range) :
    ∀ x ∈ T.central ⊤, g⁻¹*x*g ∈ T.central ⊤ := by
  let C := Subgroup.centralizer (T.τ.range : Set (G.Point K))
  have he (x : G.Point K) (hx : x ∈ T.central ⊤) : (conjugate g).point x ∈ C := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    have ht' := (Subgroup.mem_normalizer_iff.mp (Subgroup.mem_normalizer_iff''.mpr hg) t).mp ht
    have h := congrArg (conjugate g).point
      (Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hx) _ ht')
    rw [map_mul,map_mul _ x,show (conjugate g).point (g*t*g⁻¹) = t by
      simp only [conjugate_at,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]] at h
    exact h
  intro x hx
  rw [central_top,← conjugate_at]
  exact (T.central_connected ⊤).into_neutral _ he _ hx

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem maximal_central_eq (red : G.Reductive) (h : T.Maximal) : T.central ⊤ = T.τ.range := by
  let := red.domain
  have hdec := T.decompose (T.power h (G.separating_of_smooth red.smooth))
  rw [← T.central_top] at hdec
  obtain ⟨hs,hc,hp⟩ := hdec
  have adj := T.adjust red.smooth h
  have ht := T.le_central (H := ⊤) le_top
  obtain ⟨C,hC,hX⟩ := hs.in_borel
  have hb (B : Subgroup (G.Point K)) (hB : G.Borel B) (htB : T.τ.range ≤ B) :
      unipotents (T.central ⊤) ⊆ (B : Set (G.Point K)) := by
    obtain ⟨g,hg,he⟩ := adj.borel B C hB hC htB (ht.trans hX)
    exact fun x hx => (he _).mpr (hX (T.central_normalized hg x hx.1))
  have hu := adj.detects red _ hc ⟨(T.central ⊤).one_mem,0,one_pow _⟩ (fun _ hx => hx.2) hb
  apply le_antisymm _ ht
  intro x hx
  obtain ⟨t,ht',u,hu',rfl⟩ := hp x hx
  rwa [hu _ hu',mul_one]

theorem self_of_maximal (red : G.Reductive) (h : T.Maximal) : T.SelfCentralizing := by
  intro v hv
  rw [← T.maximal_central_eq red h]
  have hc : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  apply (T.central_lie hc (red.connected K) le_top).mpr
  refine ⟨?_,hv⟩
  intro a ha
  have he : a = 0 := G.separating_of_smooth red.smooth fun g => by
    rw [ha g (Subgroup.mem_top _),map_zero]
  rw [he,map_zero]

theorem structureCriteria (red : G.Reductive) (h : T.Maximal) : T.StructureCriteria := by
  let := red.domain
  have adj := T.adjust red.smooth h
  exact ⟨T.self_of_maximal red h,adj.detects red,adj.borel⟩

end CharTwo.AffineGroup.Torus
