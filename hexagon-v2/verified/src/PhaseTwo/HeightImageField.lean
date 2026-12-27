import PhaseTwo.HeightImageDrop
import PhaseTwo.HeightLevi
import CharTwo.SymbolPairLattices
import CharTwo.SymbolPairConjugacy

/-! # Strict height loss over every base field for a proper Levi in absolutely irreducible type -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open scoped TensorProduct
open HeightField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}

/-- The positive roots form a nonempty irreducible system after passing to
an algebraic closure. This definition allows arbitrary central tori. -/
def AbsolutelyIrreducible (G : AffineGroup K B) : Prop :=
  ∃ (P : (G.extendField (AlgebraicClosure K)).Flag) (u : P.Data),
    u.IndecomposableRoots u.roots

theorem proper_extension (L : Type) [Field L] [Algebra K L] (hp : ¬ Function.Injective ι.pull) :
    ¬ Function.Injective (ι.scalarExtension L).pull := by
  intro he
  apply hp
  intro a b hab
  apply (Scalar.Extends.original K L B).injective
  apply he
  rw [Scalar.incl_apply,Scalar.incl_apply,Hom.scalarExtension_pull,Hom.scalarExtension_pull,hab]

variable [CharP K 2] [Algebra.FiniteType K B]

theorem irreducible_of_aligned [IsAlgClosed K] (redG : G.Reductive)
    {Q : G.Flag} (v : Q.Data) (u : P.Data) (hir : v.IndecomposableRoots v.roots) :
    u.IndecomposableRoots u.roots := by
  obtain ⟨_,⟨c⟩⟩ := Isomorphism.inner_alignment redG Q P
  have hm (b) : c.e b ∈ v.roots ↔ b ∈ u.roots := c.root v u b
  refine ⟨?_,fun R hr hrn ho => Finset.Subset.antisymm hr ?_⟩
  · obtain ⟨a,ha⟩ := hir.1
    obtain ⟨b,rfl⟩ := c.e.surjective a
    exact ⟨b,(hm _).mp ha⟩
  have he : R.image c.e = v.roots := by
    apply hir.2
    · rw [← c.roots v u]
      exact Finset.image_mono _ hr
    · exact hrn.image _
    intro a ha b hb hn
    obtain ⟨m,hmm,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨n,rfl⟩ := c.e.surjective b
    rw [c.coroot v u ((hm n).mp hb),c.pair]
    exact ho m hmm n ((hm n).mp hb) (fun ht => hn (Finset.mem_image_of_mem _ ht))
  intro b hb
  have hbe := (hm b).mpr hb
  rw [← he] at hbe
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hbe
  exact c.e.injective ea ▸ ha

variable [Algebra.FiniteType K A]

theorem drop_geometric [IsAlgClosed K] (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi ι) (hπ : Y.Over X ι π) (d : F.Data) (u : P.Data)
    (hp : ¬ Function.Injective ι.pull) (hir : u.IndecomposableRoots u.roots)
    {m : ℤ} (hm : m ≠ 0) :
    ((height redG X).space m).map π.toLinearMap ≤ d.W Y.rep (m-1) := by
  obtain ⟨Q,e,h⟩ := common_torus redH redG ι hι F
  obtain ⟨v⟩ := Q.data_exists redG
  rw [height_closed redG X v]
  exact drop (f := π.toLinearMap) (over_points hπ) redH redG hι.1 h d v
    (not_surjective redG hp) (irreducible_of_aligned redG u v hir) hm

theorem drop_field (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hp : ¬ Function.Injective ι.pull) (hir : AbsolutelyIrreducible G)
    (hπ : Y.Over X ι π) {m : ℤ} (hm : m ≠ 0) {x : R} (hx : x ∈ (height redG X).space m) :
    π x ∈ (height redH Y).space (m-1) := by
  let L := AlgebraicClosure K
  obtain ⟨P,u,hu⟩ := hir
  obtain ⟨D⟩ := flag_existence L _ (redH.extendField L)
  obtain ⟨d⟩ := D.data_exists (redH.extendField L)
  have h := drop_geometric (redH.extendField L) (redG.extendField L) hι
    (over_scalar L hπ) d u (proper_extension L hp) hu hm
  apply (mem_height (Scalar.Extends.original K L S) (action_scalar L Y) d redH _ _).mpr
  apply h
  refine ⟨_,(height_original (Scalar.Extends.original K L R)
    (action_scalar L X) redG m x).mpr hx,?_⟩
  exact Algebra.TensorProduct.map_tmul (AlgHom.id L L) π 1 x


end
end PhaseTwo.HeightImage
