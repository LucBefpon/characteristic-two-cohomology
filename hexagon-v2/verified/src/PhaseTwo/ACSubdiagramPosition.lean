import PhaseTwo.ACSubdiagramSlice
import PhaseTwo.RepPosition

/-!
# The standard Levi determined by a dominant cocharacter

Use the inherited torus and chamber in the connected centralizer. Its
positive roots are exactly the ambient positives with zero pairing.
The torus chart identifies the full character lattices.
-/
namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi

variable {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B}
    {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G} {e : FL.P ≃ₗ[ℤ] F.P} {μ : F.Y}

structure LeviFace (d : F.Data) (ι : L.Hom G) (dL : FL.Data)
    (e : FL.P ≃ₗ[ℤ] F.P) (μ : F.Y) : Prop where
  «matches» : Matches ι e
  dominant : DominantCochar d μ
  positive : ∀ a, a ∈ dL.roots ↔ e a ∈ d.roots ∧ Lattice.pair (e a) μ = 0

theorem levi_face [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
    (hd : DominantCochar d μ) :
    ∃ H : Subgroup (G.Point K), (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧
      ∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        LeviFace d (Hull.incl H) dL e μ := by
  obtain ⟨s,π,hs,hπ⟩ := pairing_quotient μ
  let H := (subtorus F.T hs).central ⊤
  have redL := central_reductive red d hs
  let ht : F.T.τ.range ≤ H := torus_subcentral F.T hs
  let T := Hull.torus H F.T ht
  have hmax : T.Maximal := inherited_maximal red d ht
  obtain ⟨P,N,hP,hN,he,hpos⟩ := inherited_chamber redL T hmax (inherited_regular red d ht)
  let J : (Hull.scheme H).Flag := ⟨F.rank,T,hmax,P,N,hP,hN,he⟩
  obtain ⟨b⟩ := J.data_exists redL
  have hsign (a : F.P) : a ∈ b.signedRoots ↔
      a ∈ d.signedRoots ∧ Lattice.pair a μ = 0 := by
    rw [b.signed_roots redL]
    exact (subcentral_weights red d hs a).trans (and_congr_right fun _ => hπ a)
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hsub (a) (ha : a ∈ b.roots) : a ∈ d.roots := by
    have h₁ := ((hsign a).mp ((b.mem_signedRoots _).mpr (.inl ha))).1
    obtain ⟨hi,v,hv,hne,hw⟩ := (b.positive _).mp ha
    exact rank.support.positive_iff.mpr ⟨h₁,hpos _ hi _ hv hne hw⟩
  refine ⟨H,redL,central_isLevi _,J,b,LinearEquiv.refl ℤ F.P,⟨?_,hd,?_⟩⟩
  · intro t
    have ht' : pullPoints K (LinearEquiv.refl ℤ F.P).symm.toLinearMap t = t :=
      funext fun i => character_unit t i
    rw [ht']
    rfl
  intro a
  change a ∈ b.roots ↔ a ∈ d.roots ∧ Lattice.pair a μ = 0
  refine ⟨fun ha => ⟨hsub _ ha,((hsign a).mp ((b.mem_signedRoots _).mpr (.inl ha))).2⟩,?_⟩
  rintro ⟨ha,hμ⟩
  have h := (hsign _).mpr ⟨(d.mem_signedRoots _).mpr (.inl ha),hμ⟩
  rcases (b.mem_signedRoots _).mp h with h'|h'
  · exact h'
  have h₁ := rank.support.positive _ ha
  have h₂ := rank.support.positive _ (hsub _ h')
  rw [height,neg_pair] at h₂
  rw [height] at h₁
  omega

theorem LeviFace.pair (h : LeviFace d ι dL e μ) {a : FL.P} (ha : a ∈ dL.roots)
    (x : FL.P) :
    Lattice.pair (e x) (d.coroot (e a)) = Lattice.pair x (dL.coroot a) := by
  have hb := ((h.positive a).mp ha).1
  let v := (e.symm.trans ((reflEquiv dL a ha).trans e)).toLinearMap
  have hv : v ∈ F.normalizerMaps := by
    obtain ⟨n,hn⟩ := dL.reflection_normalizes a ha
    exact ⟨ι.point n,h.matches.push (w := reflEquiv dL a ha) hn⟩
  have he (i : FL.P) : v (e i) = e (dL.rootReflection a i) := by
    change e (dL.rootReflection a (e.symm (e i))) = _
    rw [e.symm_apply_apply]
  let u := d.rootReflection (e a) * v
  have hu : u ∈ F.normalizerMaps :=
    F.normalizerMaps.mul_mem (d.reflection_normalizes _ hb) hv
  have hua : u (e a) = e a := by
    change d.rootReflection (e a) (v (e a)) = _
    rw [he,dL.reflection_neg _ ha,map_neg,map_neg,d.reflection_neg _ hb,neg_neg]
  have hux : u (e x) = e x +
      (Lattice.pair x (dL.coroot a) - Lattice.pair (e x) (d.coroot (e a))) • e a := by
    change d.rootReflection (e a) (v (e x)) = _
    rw [he,dL.reflection_apply,map_sub,map_smul,map_sub,map_smul,d.reflection_neg _ hb,
      smul_neg,sub_neg_eq_add,d.reflection_apply,sub_smul,sub_add_eq_add_sub,add_sub_assoc]
  exact (sub_eq_zero.mp (no_transvection hu hua hux ((d.positive _).mp hb).1)).symm

end
end CharTwo.PhaseTwo.AC
