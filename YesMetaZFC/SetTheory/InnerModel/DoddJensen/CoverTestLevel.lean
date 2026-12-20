import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestSigma

/-! # 逐点见证将高阶商识别为 Jensen 层

任一有限参数族都可放到同一坐标。在源层逐点存在的证书因此在目标层也存在。
把此事实分别用于基本运算的图和元素的层生成证书，不使用共尾性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_pred_los_d
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X N r Ξ c S d V T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R S} {dst : Spred_d I d t.U V T}
  (h : Dj_pred_los_d t src dst) {n : Nat}
local_alias "Src" => smdl_structure_l I (R := S) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := T) dst.1.2.1
include h

/-- 允许目标参数不在常值图的像中。 -/
theoremₛ transfer_l {φ : Formula 1 n} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    (all : ∀ ρ : Env Src n, Formula.satisfies ρ φ) (σ : Env Dst n) : Formula.satisfies σ φ := by
  obtain_dep ⟨s,f,fw,out⟩ := t.tuple_l Z (fun i => (σ.bound i).val) (fun i => (σ.bound i).property)
  have hit := h.sigma_l Z pr cl s f fw σ out
  obtain_dep ⟨i,iv,ok⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) hit
  obtain_dep ⟨ρ,args⟩ := s.env_l Z src iv fw
  exact (ok ρ args).mp (all ρ)

theoremₛ elementary_l : Spred_s1map_d I c S d T t.g src.1 dst.1 := by
  refine ⟨t.map.inject,?_⟩
  intro n φ cl pr ρ σ par
  obtain_dep ⟨_,xu⟩ := t.ne_l Z
  obtain_dep ⟨s,_⟩ := t.onto_l Z xu
  obtain_dep ⟨f,rows⟩ := dj_fin_rows_l fun j => t.constant_l Z s (par j)
  have test := h.sigma_l Z pr cl s f (fun j => (rows j).1) σ (fun j => (rows j).2.1)
  obtain_dep ⟨i,iv,ok⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) test
  exact ok ρ fun j => (rows j).2.2 i iv

private theoremₛ rud_l : Rd_closed_d t.U := by
  intro o x y z xu yu zu w val
  let φ := (jc_rud_s o).code.erase
  have pr : Pr_sigma1_d (.existsE (pr_base_m φ)) := .existsE (.bounded (.pure (jc_rud_s o).delta0))
  have cl : (Definitional.Formula.existsE (pr_base_m φ)).FreeClosed :=
    pr_base_closed_l _ (jc_rud_s o).code.closed
  have all (ρ : Env Src 3) : Formula.satisfies ρ (.existsE (pr_base_m φ)) := by
    have base := ja_base_l (ZF.models_kpi_l Z) t.family.ordinal t.family.level src.1.2.1
    obtain_dep ⟨v,vx,good⟩ := base.closed.exists_l k o
      (ρ.bound 0).property (ρ.bound 1).property (ρ.bound 2).property
    refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨v,vx⟩,?_⟩
    rw [pr_base_sat_l I k src base.trans _ φ (jc_rud_s o).delta0]
    simp only [φ,jc_rud_s,schema_read,rd_graph_sat_l k]
    exact good
  let σ : Env Dst 3 := ⟨Fin.cases ⟨x,xu⟩ (Fin.cases ⟨y,yu⟩ (fun _ => ⟨z,zu⟩)),fun _ => ⟨x,xu⟩⟩
  obtain_dep ⟨v,good⟩ := (Formula.satisfies_exists_iff ..).mp (h.transfer_l Z pr cl all σ)
  have vw : Rd_fun_d o x y z v.val := by
    rw [pr_base_sat_l I k dst t.iso.transitive _ φ (jc_rud_s o).delta0] at good
    simp only [φ,jc_rud_s,schema_read,rd_graph_sat_l k] at good
    exact good
  exact rd_fun_unique_l Z.1 vw val ▸ v.property

/-- 用源层的谓词截取存在式证明目标封闭，不要求谓词本身是层内参数。 -/
theoremₛ closed_l : Ra_closed_d V t.U := by
  refine ⟨h.rud_l Z,?_⟩
  intro x xu y cut
  let φ : Formula 1 1 := .existsE (pr_cut_m (.bound 1) .newest)
  have pr : Pr_sigma1_d φ := .existsE (.bounded (.cut _ _))
  have cl : φ.FreeClosed := pr_cut_closed_l _ _ rfl rfl
  have all (ρ : Env Src 1) : Formula.satisfies ρ φ := by
    obtain_dep ⟨z,hz⟩ := ra_cut_exists_l k R (ρ.bound 0).val
    have zx := (ja_value_closed_l (ZF.models_kpi_l Z) t.family.ordinal t.family.level).2
      _ (ρ.bound 0).property z hz
    refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨z,zx⟩,?_⟩
    exact (pr_cut_term_sat_l I k src (ja_value_trans_l (ZF.models_kpi_l Z) t.family.level)
      _ (.bound 1) .newest).mpr hz
  let σ : Env Dst 1 := ⟨fun _ => ⟨x,xu⟩,fun _ => ⟨x,xu⟩⟩
  obtain_dep ⟨v,good⟩ := (Formula.satisfies_exists_iff ..).mp (h.transfer_l Z pr cl all σ)
  have val : Ra_cut_d V x v.val :=
    (pr_cut_term_sat_l I k dst t.iso.transitive (σ.push v) (.bound 1) .newest).mp good
  exact ra_cut_unique_l Z.1 val cut ▸ v.property

/-- 对目标的每个成员各取一份层生成证书。 -/
theoremₛ level_l (hw : M.IsOmega ω) : Ra_level_d V t.U := by
  apply ra_covered_level_l Z t.iso.transitive (h.closed_l Z)
  intro x xu
  let σ : Env Dst 1 := ⟨fun _ => ⟨x,xu⟩,fun _ => ⟨x,xu⟩⟩
  have cert := h.transfer_l Z pr_generation_sigma1_l pr_generation_closed_l
    (pr_generation_total_l I Z hw src t.family.ordinal t.family.level) σ
  exact pr_generation_sound_l I Z hw dst t.iso.transitive σ cert

end YesMetaZFC.SetTheory.InnerModel.Dj_pred_los_d
