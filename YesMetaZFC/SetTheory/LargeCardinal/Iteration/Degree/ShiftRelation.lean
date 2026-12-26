import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftAction

/-! # 从目标良基商反射并构造正次数作用
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' f g P P' x δ A V n h H D D' : M.Domain}
variable {F F' p v α β χ μ E E' B B' J L s c' U W G V' H' U' A' : M.Domain}
variable {ρ σ τ S' π θ L' G' α' R' K C J' e' j' μ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (src : Eu_base_d k ω c X A R d H P g) (dst : Eu_action_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' j' h)
    (oa : M.IsOrdinal χ) (lx : InnerModel.Ja_value_d C χ X)
    (old : Rs_def_d src.model (n := 2) (fun v => Ra_cut_d C (v 0) (v 1)))
    (base : Ew_source_d k ω d L H F) (edge : Eg_edge_d k ω H W f d L F)
    (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (lev : Rth_level_d k ω c X θ n E ρ) (out : Rth_level_d k ω e Y β n E' σ)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (lift : Rth_lift_d π E ρ E' σ)
    (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
include Z src dst oa lx old base edge hx hy tag tag' lev out map dd sub lift inj push

/-- 从目标作用反射原始关系良基，再构造源作用及末模型上的复制图。
源作用只给出实际低层的扩张子边和作用段，不输入待构造的商。 -/
theoremₛ Eu_base_d.copy_to_l :
    ∃ G V U J c' A' R' j, ∃ act : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j g,
      Wf_rel_d G V ∧ M.IsRestrictionOf I f j H ∧ M.MemberSubset W U ∧
      (∀ p x, Eg_denote_d ω H f d L H p x → Rd_entry_d p x J) ∧
      ∃ α D μ α' D' μ' τ, Ra_height_d α U ∧ Ra_height_d α' U' ∧
        Rth_level_d k ω c' U α n D μ ∧ Rth_level_d k ω e' U' α' n D' μ' ∧
        Ej_copy_d k ω L L' π s j j' τ act.quot.target dst.quot.target ∧
        Ilc_outcome_d k ω n θ β ρ α α' j τ D μ D' μ' src.model dst.quot.source.model
          act.quot.target dst.quot.target := by
  have hw := src.omega
  haveₛ⟨_,crit,_⟩ := edge.critical
  have top := src.top_row_l Z oa lx old hx (hw.subset_limitOrdinal k (crit.limit_l Z edge.map)) tag lev
  have shift := ej_map_l Z src dst.quot.source map dd sub tag tag' lev out top.low lift
  haveₛ⟨G,V,raw⟩ := ew_raw_l Z hw d L P X F
  have wf := shift.well_founded_l Z base inj push raw dst.quot.raw (dst.quot.collapse.well_founded_l k)
  haveₛ⟨U,J,col⟩ := wc_map_exists_l Z wf
  haveₛ⟨c',A',R',uq⟩ := src.quotient_l Z oa lx old base raw col
  haveₛ⟨j,act,res,wu,read⟩ := uq.action_l Z edge
  haveₛ⟨α,ou,hu⟩ := KP.ordinal_part_l k col.transitive
  haveₛ⟨α',ou',hu'⟩ := KP.ordinal_part_l k dst.quot.collapse.transitive
  have nw := lev.unfold_l.1
  haveₛ⟨D,μ,low⟩ := rth_level_exists_l Z hw ou c' U n nw
  haveₛ⟨D',μ',upper⟩ := rth_level_exists_l Z hw ou' e' U' n nw
  haveₛ⟨τ,copy,answer⟩ := act.copy_l Z dst hx hy tag tag' lev out map dd sub lift inj push hu hu' low upper
  exact ⟨G,V,U,J,c',A',R',j,act,wf,res,wu,read,α,D,μ,α',D',μ',τ,hu,hu',low,upper,copy,answer⟩

end YesMetaZFC.SetTheory.LargeCardinal
