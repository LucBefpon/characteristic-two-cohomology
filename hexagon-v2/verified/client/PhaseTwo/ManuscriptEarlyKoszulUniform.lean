import PhaseTwo.ManuscriptEarlyKoszulRotation

/-! # Uniformity in the flag and choice of generators -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable {U V : Slots I} {k : Arrow R U V}

theorem good_rotate (S : Series d R) (q : d.SectionData) (g : G.Point K)
    {t : Arrow R V Y} {v : Arrow R U X}
    (h : f.comp v = t.comp ((S.rotate g).mat k))
    {y} (hy : y ∈ good d k a μ) : v.act A ((S.rotate g).hom ∘ y) ∈ good d f a μ := by
  induction hy using Submodule.span_induction with
  | zero =>
    have e : (S.rotate g).hom ∘ (0 : U.idx → A) = 0 := funext fun _ => map_zero _
    rw [e,map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have e : (S.rotate g).hom ∘ (a+b) =
        (S.rotate g).hom ∘ a + (S.rotate g).hom ∘ b := funext fun _ => map_add _ _ _
    rw [e,map_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : (S.rotate g).hom ∘ (c • a) = c • ((S.rotate g).hom ∘ a) :=
      funext fun _ => map_smul (Arc.leftPull g) _ _
    have hh (x) : v.act A (c • x) = c • v.act A x := ((v.act A).restrictScalars K).map_smul c x
    rw [e,hh]
    exact Submodule.smul_mem _ _ ha
  | mem _ hm =>
    obtain ⟨b,hb,z,hz,rfl⟩ := hm
    have e : (S.rotate g).hom ∘ (b • z) = G.regularL g b • ((S.rotate g).hom ∘ z) :=
      funext fun _ => map_mul (Arc.leftPull g) _ _
    rw [e,map_smul]
    rw [← S.twist_zero q] at hz
    have hh := Arrow.cycle_map h (S.rotate_cycle g hz)
    rw [S.twist_zero q] at hh
    exact basic_good (d.inducedSpace_stable _ g _ hb) hh

theorem Kills.rotate (hf : Stage R n f) (hh : Kills S q f a ν u) (g : G.Point K) :
    Kills S q f a ν (G.regularL g u) := by
  obtain ⟨r,v,s,t,hr,hv,he⟩ := S.compare g hf hf
  intro μ x hx
  have hc := Arrow.cycle_map hr (S.rotate_cycle g⁻¹ hx)
  have hm := good_rotate S q g hv (hh μ _ hc)
  have e (y : X.idx → A) : (S.rotate g).hom ∘ (u • y) =
      G.regularL g u • ((S.rotate g).hom ∘ y) :=
    funext fun _ => map_mul (Arc.leftPull g) _ _
  have he' : (S.rotate g).hom ∘ ((S.rotate g⁻¹).hom ∘ x) = x :=
    funext fun _ => S.rotate_inv g _
  rw [e,map_smul,← Scalar.act,he',← Arrow.comp_act,he,Arrow.id_act] at hm
  exact hm

omit [Algebra.FiniteType K A] in
theorem Series.same (S : Series d R) (hf : Stage R n f) (hk : Stage R n k)
    {M : Parts R A} (h : At k M n 0) : At f M n 0 := by
  obtain ⟨r,v,s,t,hr,hv,he⟩ := S.compare 1 hf hk
  rw [inv_one,S.rotate_one] at hr
  rw [S.rotate_one] at hv he
  intro a ha x hx
  have hm := h a ha (Arrow.cycle_map hr hx)
  suffices v.act A (r.act A x) ∈ trivialCycles f M a by
    rwa [← Arrow.comp_act,he,Arrow.id_act] at this
  apply hk.trivial_induction (P := fun y => v.act A y ∈ trivialCycles f M a) _ _ _ hm
  · rw [map_zero];exact Submodule.zero_mem _
  · intro u w hu hw;rw [map_add];exact Submodule.add_mem _ hu hw
  · intro b hb z hz y hy
    rw [map_smul]
    have hh := Basic.mem (Basic.coeff hb hz (Arrow.cycle_map hv hy))
    convert hh using 1
    funext i
    exact mul_comm _ _

end
end PhaseTwo.Manuscript.Koszul
