import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTruth

/-! # 用一个存在块判定任意内部条目
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x a A V n z h D p u v α B Q T W ρ σ : M.Domain}
variable {θ K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Rth_level_d.bound_subset_l {l : M.Models KP} (ht : Ra_height_d θ X) (ot : M.IsOrdinal θ)
    (row : Rth_level_d l ω c X θ n D ρ) : M.MemberSubset ρ X :=
  fun _ h => ((ht _).mp (row.unfold_l.2.1.sub_l ot _ h)).1

/-- 判断某一条目时不要求整张表在载体内。 -/
theoremₛ Rth_positive_d.line_l {l : M.Models KP} (tab : Rth_positive_d l ω c X D ρ a p T) :
    M.mem z T ↔ ∃ W, Rth_positive_d l ω c X D ρ a p W ∧ M.mem z W :=
  ⟨fun h => ⟨T,tab,h⟩,fun ⟨_,other,h⟩ => Rth_positive_d.unique_l other tab ▸ h⟩

include Z

/-- 仅在载体上核对条目便足以认出一个内部候选表。
任意合法条目由自然数和界以下的有限序列编码。 -/
theoremₛ Rth_positive_d.of_lines_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (x : Ja_value_d A α X)
    (ax : M.mem a X) (tx : M.mem T X)
    (test : ∀ z, M.mem z X →
      (M.mem z T ↔ ∃ W, Rth_positive_d k ω c X D ρ a p W ∧ M.mem z W)) :
    Rth_positive_d k ω c X D ρ a p T := by
  have tr := ja_value_trans_l K x
  haveₛ⟨V,tab⟩ := rth_positive_exists_l Z hw c X D ρ a p
  have sub : M.MemberSubset V X := by
    intro z zv
    haveₛ⟨_,_,_,_,_,_,_,u,_,yes⟩ := (tab z).mp zv
    haveₛ⟨Q,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := u) hw
    haveₛ⟨n,zero,_⟩ := hw.1.1
    have base : Rth_table_d k ω c X a n a u Q := .inl ⟨zero,mc⟩
    exact base.bounded_l Z hw (ja_value_closed_l K oa x).1
      (ja_nat_subset_l Z hw x ax) (tr _ ax) z ((mc z).mpr yes)
  have eq := Z.1.eq_of_same_members T V fun z =>
    ⟨fun h => tab.line_l.mpr ((test z (tr _ tx _ h)).mp h),
     fun h => (test z (sub _ h)).mpr (tab.line_l.mp h)⟩
  exact eq.symm ▸ tab

/-- 同一个六元公式询问下一行任意一个条目。允许整张表在模型之外，
因此该判据也能用于投射处的极限反射。 -/
theoremₛ rg_query_formula_l (hw : M.IsOmega ω) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {A B α c X R D σ}, M.IsOrdinal α → Ja_value_d A α X →
      ∀ hs : Spred_d I c X B R, Ra_closed_d B X → M.MemberSubset σ X →
      ∀ (v : Fin 3 → M.Domain), (∀ i, M.mem (v i) X) →
        ((∃ T, Rth_positive_d k ω c X D σ (v 1) (v 2) T ∧ M.mem (v 0) T) ↔ Rg_block_d hs D σ φ v) := by
  haveₛ⟨φ,s1,cl,read⟩ := rg_block_formula_l Z hw
  refine ⟨φ,s1,cl,?_⟩
  intro A B α c X R D σ oa lx hs cx low v inside
  haveₛ⟨T,tab⟩ := rth_positive_exists_l Z hw c X D σ (v 1) (v 2)
  have row := read oa lx hs cx low (inside 1) (inside 2) tab (v 0) (inside 0)
  have eq : (fun i : Fin 3 => [v 0,v 1,v 2].get i) = v := by rowₛ
  rw [eq] at row
  exact tab.line_l.symm.trans row

end YesMetaZFC.SetTheory.InnerModel
