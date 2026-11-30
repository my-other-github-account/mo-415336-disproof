import OMAStatements.S_mo_415336

/- MathOverflow 415336 (Jxt921), on Wolff, Corollary 2.9(ii).
   Ansi Bai gave a cyclic-group inversion counterexample using C4.
   Here C3 suffices, with quotient map distinguishing zero from nonzero. -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.S_mo_415336

private abbrev A₃ : EnrichedCategory (Type) Unit where
  Hom _ _ := Fin 3
  id _ := TypeCat.ofHom fun _ => 0
  comp _ _ _ := TypeCat.ofHom fun p => p.1 + p.2
  id_comp _ _ := by apply ConcreteCategory.hom_ext; intro x; change 0 + x = x; simp
  comp_id _ _ := by apply ConcreteCategory.hom_ext; intro x; change x + 0 = x; simp
  assoc _ _ _ _ := by apply ConcreteCategory.hom_ext; intro p; exact add_assoc _ _ _
private def g₃ (_ _ : Unit) : (Fin 3 : Type) ⟶ Fin 3 := TypeCat.ofHom fun x => -x
private def q₃ (_ _ : Unit) : (Fin 3 : Type) ⟶ Bool := TypeCat.ofHom fun x => decide (x ≠ 0)
private theorem coeq₃ (X Y : Unit) : IsCoequalizer (𝟙 _) (g₃ X Y) (q₃ X Y) := by
  constructor
  · apply ConcreteCategory.hom_ext; intro x; fin_cases x <;> rfl
  · intro Z k hk
    have h12 := ConcreteCategory.congr_hom hk (1 : Fin 3)
    change k 1 = k 2 at h12
    refine ⟨TypeCat.ofHom (fun b => if b then k 1 else k 0), ?_, ?_⟩
    · apply ConcreteCategory.hom_ext; intro x; fin_cases x <;> first | rfl | exact h12
    · intro l hl; apply ConcreteCategory.hom_ext; intro b; cases b
      · exact ConcreteCategory.congr_hom hl (0 : Fin 3)
      · exact ConcreteCategory.congr_hom hl (1 : Fin 3)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro hyp
  have hi : PreservesEnrichment A₃ A₃ (fun _ _ => 𝟙 _) := by
    constructor <;> intros <;> simp
  have hg : PreservesEnrichment A₃ A₃ g₃ := by
    constructor
    · intro X; apply ConcreteCategory.hom_ext; intro x; change -(0 : Fin 3) = 0; decide
    · intro X Y Z; apply ConcreteCategory.hom_ext; intro p; change Fin 3 × Fin 3 at p; change -(p.1 + p.2 : Fin 3) = -p.1 + -p.2; exact neg_add _ _
  obtain ⟨E,e,h⟩ := hyp Type Unit A₃ A₃ (fun _ _ => 𝟙 _) g₃ (fun _ _ => 𝟙 _) hi hg hi (by intros; simp) (fun _ _ => Bool) q₃ coeq₃
  let p := q₃ () () ≫ eqToHom (congrFun (congrFun e ()) ()).symm
  have hc := h.2 () () ()
  have h1 := ConcreteCategory.congr_hom hc ((1,1) : Fin 3 × Fin 3)
  have h2 := ConcreteCategory.congr_hom hc ((2,1) : Fin 3 × Fin 3)
  change p 2 = E.comp () () () (p 1,p 1) at h1
  change p 0 = E.comp () () () (p 2,p 1) at h2
  have hp : p 1 = p 2 := rfl
  rw [← hp] at h2
  have inj := (ConcreteCategory.bijective_of_isIso (eqToHom (congrFun (congrFun e ()) ()).symm)).injective
  have he : q₃ () () 2 = q₃ () () 0 := inj (h1.trans h2.symm)
  exact Bool.noConfusion he
