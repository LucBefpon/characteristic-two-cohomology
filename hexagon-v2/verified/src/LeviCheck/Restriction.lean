import LeviCheck.Sections
import LeviCheck.Refine

/-!
# Levi restriction of the untwisted algebras

Choose a single ambient flag suited to the given Levi flag. Every
ambient costandard has a finite Levi filtration in that chamber, so the
verified exhaustive filtrations of the two algebras can be refined.
-/
namespace LeviCheck
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint.Levi
open CharTwo.ExtensionA204.SplittingUpgrades

noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
  {L : AffineGroup K A} {G : AffineGroup K B}

/-- The precise good restriction input of the public release, proved for
the entire untwisted self-Ext algebra and any choice of Levi flag. -/
theorem leviGoodRestriction (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data) :
    LeviGoodRestriction redG ι dL := by
  obtain ⟨_, dG, h⟩ := levi_induced_chains redL redG ι hι dL
  exact Refine.leviGoodRestriction redG ι dG dL (fun i _ => h i)

/-- The source of the Tate restriction also has a good Levi filtration,
directly from its own ambient filtration. -/
theorem tateGoodRestriction (redL : L.Reductive) (redG : G.Reductive)
    (ι : L.Hom G) (hι : IsLevi ι) {FL : L.Flag} (dL : FL.Data) :
    Nonempty (dL.GoodFiltration ((G.tateUntwist redG.smooth).alongHom ι)) := by
  obtain ⟨_, dG, h⟩ := levi_induced_chains redL redG ι hι dL
  exact Refine.tateGoodRestriction redG ι dG dL (fun i _ => h i)

end
end LeviCheck
