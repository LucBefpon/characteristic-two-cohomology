import PhaseTwo.SpectrumDescent
import PhaseTwo.SliceDimension
import PhaseTwo.MultiplicityDegree
import PhaseTwo.ResidualProductDegree

/-! # The degree inequality in the based root data -/
namespace PhaseTwo.Spectrum
open _root_.PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Rigidity
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
variable {redM : M.Reductive} {zM : Null M} {hρ : Function.Surjective ρ}

theorem group_properties (red : G.Reductive) (x : Null G) :
    Algebra.FiniteType K (groupRing red x) ∧ StronglyFRegular (groupRing red x) := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨_,⟨_,_,g⟩,_⟩ := paired_face.{0} red d x
  exact ⟨g.ring.finite,g.ring.strong⟩

theorem group_degree (red : G.Reductive) (d : F.Data)
    (hy : IsConj (expPoint red x).val y) (hv : F.Implements y v.toLinearMap) :
    letI := group_domain red x
    Degree.degree (groupRing red x).val.toRingHom Subtype.val_injective =
      2 ^ (p_w d v + a_w v) := by
  let := group_domain red x
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hi := (On.orbit hy).square
  have h := weyl_of_normalizer red d hv ((invol_iff _).mp hi)
  refine (model_degree (group_model red x) (G.separating_of_smooth red.smooth)).trans ?_
  change 2 ^ Module.finrank K ((G.involutionAction red.smooth).orbitDifferential
    (involutionEval (expPoint red x).val (expPoint red x).property)).range = _
  rw [involution_rank_conjugate red.smooth _ hi hy,
    involution_orbitDifferential_rank red.smooth rank h.involutive h.signed_mem hv hi]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem fixed_count (p : Plus F w n hρ) (b : FixedBase d w e dM ρ)
    (hw : WeylInvolution d w) (hv : WeylInvolution d v)
    (hn : ∀ a, w a = -a → v a = -a) (hu : ∀ a, ρ (v a) = u (ρ a))
    (sig : d.Signed) (sig' : dM.Signed) : p_w d w + p_w dM u = p_w d v := by
  have hh (a : F.P) (ha : w a = a) : w (v a) = v a := by
    have he := nested_fixed hw hv hn
      (b := a + v a) (by rw [map_add,hv.involutive,add_comm])
    rw [map_add,ha] at he
    exact add_left_cancel he
  have hm : (d.roots.filter (fun a => v a = a)).image ρ =
      dM.roots.filter (fun a => u a = a) := by
    ext t
    rw [Finset.mem_image,Finset.mem_filter,b.positive]
    constructor
    · rintro ⟨a,h,rfl⟩
      obtain ⟨ha,hf⟩ := Finset.mem_filter.mp h
      exact ⟨⟨a,ha,nested_fixed hw hv hn hf,rfl⟩,by rw [← hu,hf]⟩
    rintro ⟨⟨a,ha,hf,rfl⟩,he⟩
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,p.inj_fixed (hh a hf) hf ((hu _).trans he)⟩,rfl⟩
  have hc := Finset.card_filter_le dM.roots (fun t => u t = t)
  have he := b.count p sig
  have hi : Set.InjOn ρ (↑(d.roots.filter (fun a => v a = a)) : Set F.P) := fun _ h _ h' t =>
    p.inj_fixed (nested_fixed hw hv hn (Finset.mem_filter.mp h).2)
      (nested_fixed hw hv hn (Finset.mem_filter.mp h').2) t
  have hs := Finset.card_image_of_injOn hi
  rw [hm] at hs
  rw [p_w_eq_N_sub_fixed_pos sig' u,p_w_eq_N_sub_fixed_pos sig v,hs]
  change _ ≤ dM.N at hc
  omega

theorem exponent_bound {d p p' p₀ a a' a₀ : ℕ} (hp : p+p' = p₀)
    (ha : d * 2 ^ a₀ ≤ 2 ^ (a + a')) :
    2 ^ (p₀ + a₀) * d ≤ 2 ^ (p + a) * 2 ^ (p' + a') := by
  rw [← hp,pow_add _ (p+p'),mul_assoc,mul_comm (2^a₀),← pow_add,
    show p+a+(p'+a') = p+p'+(a+a') by omega,pow_add _ (p+p') (a+a')]
  exact Nat.mul_le_mul_left _ ha


end
end PhaseTwo.Spectrum
