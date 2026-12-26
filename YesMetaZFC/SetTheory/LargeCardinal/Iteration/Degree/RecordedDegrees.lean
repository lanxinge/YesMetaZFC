import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FailureCauses

/-! # 极限节点的区间分析与起点选择
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S g P i x r A V z t h D p u α β m : M.Domain}
variable {B J Q T U W G ρ θ O C l : M.Domain}

section
/-- 从 i 到 t 的闭树区间，区间中的序数不必在通常次序下连续。 -/
def Ili_interval_d (T i t J : M.Domain) : Prop :=
  ∀ r, M.mem r J ↔ Rd_entry_d i r T ∧ Rd_entry_d r t T

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (base : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include CM tree models root base empty pred

/-- 从所选起点到一个严格较晚的极限站，验证所有投影的次数并构造生成参数的像，
或者找出区间内第一次失败的真正后继。起点可以在最后一次下降之后。 -/
theoremₛ Itp_predicate_d.interval_l (it : Rd_entry_d i t T) (lt : M.mem i t)
    (limit : M.IsLimitOrdinal t)
    (start : Ili_view_d k O P i U C u S θ) (lev : Rth_level_d k ω u U θ m D ρ)
    (lim : M.IsLimitOrdinal ρ) (px : M.mem p U) (gen : Rp_row_gen_d k ω θ m ρ start.2.2.1 p)
    (dest : Ili_view_d k O P t Y B e V β) :
    ∃ J, Ili_interval_d T i t J ∧
      (Ili_result_d k ω J O G P i t m p Y B e V β dest ∨
        Ili_break_d k ω T J O G R P i m p ∧
          (Ili_mismatch_d k ω T J O G R P m ∨ Ili_lacks_d k ω θ m start.2.2.1)) := by
  have graph := tree.diagram
  have ord := graph.order
  have data := pred.indexed_l CM tree models root base empty
  haveₛ⟨ia,ta⟩ := ord.bound _ _ it
  letₛ J := ⟪r ∈ α | rd_entry0_sat_l(i,r,T) ∧ rd_entry0_sat_l(r,t,T)⟫
  have seg : Ili_interval_d T i t J := fun r =>
    (hJ _).trans (and_iff_right_of_imp fun h => (ord.bound _ _ h.1).2)
  have ij := (seg _).mpr ⟨ord.refl _ ia,it⟩
  have tj := (seg _).mpr ⟨it,ord.refl _ ta⟩
  have all r (rj : M.mem r J) := ((seg _).mp rj).1
  have between : Itp_between_d T J i := fun {_ _} rj ih hr =>
    (seg _).mpr ⟨ih,ord.trans _ _ _ hr ((seg _).mp rj).2⟩
  refine ⟨J,seg,?_⟩
  rcases pred.first_failure_l CM tree models root base empty ij all between start lev lim px gen with
    good | bad
  · have cover := (tree.limits t ta limit).covered_l Z graph ij between tj it lt
    exact .inl (data.project_l Z tree.omega start lev px gen ij all tj lt cover
      (fun r rj _ => good r rj) dest)
  have fail := bad.expose_l Z data tree.omega ij all start lev px gen
  exact .inr ⟨fail,fail.origin_l CM tree models root base empty pred ij all between start lev px gen⟩
end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

/-- 起点的逐行检验不依赖于日后选择哪条共尾枝。 -/
theoremₛ Ili_tree_d.first_row_l (hw : M.IsOmega ω) (ia : M.mem i α) (mw : M.mem m ω) :
    ∃ U C u V θ D ρ, ∃ src : Ili_view_d k O P i U C u V θ,
      Rth_level_d k ω u U θ m D ρ ∧
      ((¬ M.IsLimitOrdinal ρ ∧ M.mem ρ θ ∧
        ∃ p, M.mem p U ∧ ∃ W, Rth_table_d k ω u U θ m ρ p W ∧ ¬ M.mem W U) ∨
      M.IsLimitOrdinal ρ ∧
        ((∃ g, Ru_at_d k ω u U θ m g ∧
          ∀ p, M.mem p U → ∃ x, M.mem x U ∧ ¬ Rp_term_d ω ρ src.2.2.1 g p x) ∨
        ∃ p, M.mem p U ∧ Rp_row_gen_d k ω θ m ρ src.2.2.1 p)) := by
  haveₛ⟨U,C,u,V,θ,src⟩ := tree.view_l Z ia
  haveₛ⟨_,⟨_,oa,lx⟩,wu,ot⟩ := tree.data_l Z ia src
  haveₛ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot u U m mw
  refine ⟨U,C,u,V,θ,D,ρ,src,lev,?_⟩
  by_cases lim : M.IsLimitOrdinal ρ
  case neg =>
    have rt := (lev.unfold_l.2.1.1.resolve_left fun eq =>
      lim (eq.symm ▸ src.2.2.2.nonempty_limit_l Z oa lx wu)).1
    exact .inl ⟨lim,rt,lev.missing_l Z hw ot rt⟩
  refine .inr ⟨lim,?_⟩
  by_cases some : ∃ p, M.mem p U ∧ Rp_row_gen_d k ω θ m ρ src.2.2.1 p
  · obtain ⟨p,px,gen⟩ := some
    exact .inr ⟨p,px,gen⟩
  haveₛ⟨g,tag⟩ := lev.kind_l
  refine .inl ⟨g,tag,fun p px => ?_⟩
  apply Classical.byContradiction
  intro no
  exact some ⟨p,px,g,tag,fun x xx => Classical.byContradiction fun bad => no ⟨x,xx,bad⟩⟩
end

/-- 给定起点和行号后的全部结果。投射不是极限时给出一张真实缺表，
没有生成参数时逐参数给出漏掉的对象。其余情形只剩实际操作上的失败或极限计算。 -/
def Ili_analysis_d (l : M.Models KP) (ω T O G R P i t m Y B e S β : M.Domain)
    (dest : Ili_view_d l O P t Y B e S β) : Prop :=
  ∃ U C u Q θ D ρ, ∃ src : Ili_view_d l O P i U C u Q θ,
    Rth_level_d l ω u U θ m D ρ ∧
      ((¬ M.IsLimitOrdinal ρ ∧ M.mem ρ θ ∧
        ∃ p, M.mem p U ∧ ∃ W, Rth_table_d l ω u U θ m ρ p W ∧ ¬ M.mem W U) ∨
      M.IsLimitOrdinal ρ ∧
        ((∃ g, Ru_at_d l ω u U θ m g ∧
          ∀ p, M.mem p U → ∃ x, M.mem x U ∧ ¬ Rp_term_d ω ρ src.2.2.1 g p x) ∨
        ∃ p, M.mem p U ∧ Rp_row_gen_d l ω θ m ρ src.2.2.1 p ∧
          ∃ J, Ili_interval_d T i t J ∧
            (Ili_result_d l ω J O G P i t m p Y B e S β dest ∨
              Ili_break_d l ω T J O G R P i m p ∧
                (Ili_mismatch_d l ω T J O G R P m ∨ Ili_lacks_d l ω θ m src.2.2.1))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (base : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include CM tree models root base empty pred

/-- 行、投射以及所需的模型码全部在树上构造，只输入起点、末点和行号。 -/
theoremₛ Itp_predicate_d.analysis_l (it : Rd_entry_d i t T) (lt : M.mem i t)
    (limit : M.IsLimitOrdinal t) (mw : M.mem m ω) (dest : Ili_view_d k O P t Y B e S β) :
    Ili_analysis_d k ω T O G R P i t m Y B e S β dest := by
  have data := pred.indexed_l CM tree models root base empty
  have ia := (tree.diagram.order.bound _ _ it).1
  haveₛ⟨U,C,u,V,θ,D,ρ,src,lev,split⟩ := data.first_row_l Z tree.omega ia mw
  refine ⟨U,C,u,V,θ,D,ρ,src,lev,split.imp_right fun ⟨lim,rest⟩ => ⟨lim,rest.imp_right ?_⟩⟩
  rintro ⟨p,px,gen⟩
  exact ⟨p,px,gen,pred.interval_l CM tree models root base empty it lt limit src lev lim px gen dest⟩

end YesMetaZFC.SetTheory.LargeCardinal
