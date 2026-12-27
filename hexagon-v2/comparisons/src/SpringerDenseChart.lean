import SpringerDerivedTorus

/-!
# A dominant polynomial chart for a geometrically perfect group

Use separate affine coordinates for a unit and its inverse in each
Gauss word. The polynomial family need only contain the big cell in
its image. It gives an injection of the entire coordinate algebra.
-/
noncomputable section
namespace SpringerDenseChart
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerDerivedTorus
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A J : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P}
    {x y : J → G.Point K}

/-- The family is contained in the image of an affine space. -/
def Contained (x : J → G.Point K) : Prop :=
  ∃ (I : Type), Finite I ∧ ∃ P : Patch G I, ∀ j, ∃ t, atPoint P t = x j

theorem Contained.const (v : G.Point K) : Contained (fun _ : J => v) := by
  refine ⟨Unit,inferInstance,base _ v,fun _ => ⟨fun _ => 0,?_⟩⟩
  rw [atPoint,extend_base]
  exact Point.ext (AlgHom.ext fun _ => rfl)

theorem Contained.mul (hx : Contained x) (hy : Contained y) :
    Contained (fun j => x j * y j) := by
  obtain ⟨I,hI,P,hP⟩ := hx
  obtain ⟨L,hL,Q,hQ⟩ := hy
  let R : Patch G (I ⊕ L) := Point.extend (MvPolynomial.rename Sum.inl) P *
    Point.extend (MvPolynomial.rename Sum.inr) Q
  refine ⟨I ⊕ L,inferInstance,R,fun j => ?_⟩
  obtain ⟨s,hs⟩ := hP j
  obtain ⟨t,ht⟩ := hQ j
  refine ⟨Sum.elim s t,?_⟩
  have he (r : I ⊕ L → K) : atPoint R r = atPoint P (r ∘ Sum.inl) * atPoint Q (r ∘ Sum.inr) := by
    rw [←at_rename P,←at_rename Q]
    exact map_mul _ _ _
  rw [he]
  exact congrArg₂ (· * ·) hs ht

theorem Contained.inv (hx : Contained x) : Contained (fun j => (x j)⁻¹) := by
  obtain ⟨I,hI,P,hP⟩ := hx
  refine ⟨I,hI,P⁻¹,fun j => ?_⟩
  obtain ⟨s,hs⟩ := hP j
  refine ⟨s,?_⟩
  rw [atPoint,map_inv]
  exact congrArg Inv.inv hs

theorem Contained.root [Infinite K] (q : F.Parameter a) (s : J → K) :
    Contained (fun j => q.u (s j)) := by
  let P : Patch G Unit := Point.extend (Polynomial.aeval (MvPolynomial.X ())) q.path
  refine ⟨Unit,inferInstance,P,fun j => ⟨fun _ => s j,?_⟩⟩
  rw [atPoint,show P = _ from rfl,root_apply,MvPolynomial.aeval_X]

theorem Contained.coroot [Infinite K] (q : Pin d a) (z : J → Kˣ) :
    Contained (fun j => F.T.τ (cocharacter (d.coroot a) (z j))) := by
  have he : (fun j => F.T.τ (cocharacter (d.coroot a) (z j))) =
      fun j => (q.plus.u (↑(z j)⁻¹ : K) * q.n)⁻¹ * q.minus.u (z j) *
        (q.plus.u (↑(z j)⁻¹ : K))⁻¹ := by
    funext j
    rw [q.gauss]
    group
  rw [he]
  have h := Contained.root q.plus (fun j => (↑(z j)⁻¹ : K))
  exact ((h.mul (.const q.n)).inv.mul (.root q.minus (fun j => z j))).mul h.inv

theorem Contained.torus [Infinite K] (P : Pins d) (z : J → Node d → Kˣ) :
    Contained (fun j => F.T.τ (corootProduct d K (z j))) := by
  have hs (s : Finset (Node d)) :
      Contained (fun j => F.T.τ (∏ i ∈ s, cocharacter (d.coroot i.val) (z j i))) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,map_one]; exact .const _
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi,map_mul]
      exact (Contained.coroot (P _ (node_root i)) (fun j => z j i)).mul ih
  have he (j : J) : corootProduct d K (z j) =
      ∏ i : Node d, cocharacter (d.coroot i.val) (z j i) := by
    funext k
    rw [Finset.prod_apply]
    rfl
  simp only [he]
  exact hs Finset.univ

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem dense_chart (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    ∃ I : Type, Finite I ∧ ∃ φ : A →ₐ[K] MvPolynomial I K, Function.Injective φ := by
  obtain ⟨c⟩ := oppositeCharts g (ManuscriptBound.root_rank g)
  obtain ⟨P⟩ := g.pins
  let W := ↥(BigCell.lower d) × (Node d → Kˣ) × ↥(upper d)
  have hl : Contained (fun w : W => w.1.val) :=
    ⟨↥d.roots,inferInstance,c.left.patch,fun w =>
      ⟨_,c.left.covers _ (lower_le g w.1.property)⟩⟩
  have hu : Contained (fun w : W => w.2.2.val) :=
    ⟨↥d.roots,inferInstance,c.right.patch,fun w =>
      ⟨_,c.right.covers _ (upper_le g w.2.2.property)⟩⟩
  obtain ⟨I,hI,Q,hQ⟩ := (hl.mul (Contained.torus P (fun w : W => w.2.1))).mul hu
  refine ⟨I,hI,Q.eval,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply BigCell.dense g
  intro l hl' t u hu'
  obtain ⟨z,rfl⟩ := coroot_points g hp t
  obtain ⟨v,hv⟩ := hQ (⟨l,hl'⟩,z,⟨u,hu'⟩)
  change atPoint Q v = l * F.T.τ (corootProduct d K z) * u at hv
  rw [←hv,patch_eval,hf,map_zero]

#print axioms dense_chart

end SpringerDenseChart
