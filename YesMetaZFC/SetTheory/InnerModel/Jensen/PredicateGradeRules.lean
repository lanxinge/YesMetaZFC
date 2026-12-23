import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedBlock

/-! # 单表关系的换元和量化
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R f i x r n h D F v m B L σ : M.Domain}

variable {interp : kpair_convention_l.Interpretation M} {hs : Spred_d interp c X B R}
variable {m r : Nat} {Φ Ψ : (Fin m → M.Domain) → Prop}

theoremₛ Rg_def_d.congr_l (h : Rg_def_d hs D σ Φ)
    (eq : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Ψ v)) : Rg_def_d hs D σ Ψ :=
  Rdf_query_d.congr_l (D := D) (σ := σ) (L := fun {_} => Rs_def_d hs) (Φ := Φ) h eq

theoremₛ Rg_def_d.reindex_l (h : Rg_def_d hs D σ Φ) (f : Fin m → Fin r) :
    Rg_def_d hs D σ (n := r) (fun v => Φ (fun i => v (f i))) :=
  Rdf_query_d.rename_l (D := D) (σ := σ) (Φ := Φ) (rs_closed_l hs) h f

theoremₛ Rg_def_d.exists_l {F : (Fin (m+1) → M.Domain) → Prop} (h : Rg_def_d hs D σ F) :
    Rg_def_d hs D σ (n := m) (fun v => ∃ x, M.mem x X ∧ F (Fin.cases x v)) :=
  Rdf_query_d.ex_l (D := D) (σ := σ) (F := F) (rs_closed_l hs) h

end YesMetaZFC.SetTheory.InnerModel
