import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeKinds
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePromotion

/-! # 当前理论行的前一级语言
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i A n t h D v w α β E B T W σ τ θ K : M.Domain}
variable {l : M.Domain}

/-- 确定第 n 行真正使用的查询语言。自然数 n 在模型内部计数。 -/
abbrev Ru_at_d (l : M.Models KP) (ω c X θ n : M.Domain) (g : Ru_kind M) : Prop :=
  match g with
  | .one => Num_d 0 n
  | .step β i E τ => β = θ ∧ M.SuccessorOf n i ∧ Rth_level_d l ω c X θ i E τ

/-- 表 D 所记录的那一级公式。首行是一级存在式，
其余行可以询问前一行的完整理论。 -/
structure Rk_prev_d (l : M.Models KP) (ω c X θ D : M.Domain) (g : Ru_kind M) : Prop where
  ready : Ru_ready_d l ω c X ω g
  row : Ru_row_d l ω c X θ D g

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 由当前的理论行及此前的投射界给出前一级语言。
后继行在 ω 上有完整表，即可在前一级代入参数并合取查询。 -/
theoremₛ Rg_level_d.prev_l (ht : Ra_height_d θ X)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n) :
    ∃ g, Ru_at_d k ω c X θ n g ∧ Rk_prev_d k ω c X θ D g := by
  rcases layer.theory.unfold_l.2.2 with ⟨zero,base⟩ | ⟨i,in',E,τ,succ,lev,next⟩
  · have pr := layer.theory.first_l Z hw oa lx hs cl ht old zero layer.wide
    exact ⟨.one,zero,⟨σ,pr,layer.wide⟩,base⟩
  have earlier : Rth_above_d k ω c X θ ω i := fun _ h => high _ ((succ _).mpr (.inl h))
  have low := lev.layer_l Z hw oa lx ht hs cl old earlier (high _ in' _ _ lev)
  exact ⟨.step θ i E τ,⟨rfl,succ,lev⟩,⟨ht,low,earlier,D,next,layer.theory.unfold_l.2.1.2 _ layer.wide⟩,next⟩

variable {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include prior

/-- 当前次数可以直接调用前一级的任意带参关系。 -/
theoremₛ Rk_prev_d.raise_l (layer : Rg_level_d k ω c X θ n D σ) {l : Nat}
    {Φ : (Fin l → M.Domain) → Prop} (test : Ru_def_d hs g Φ) : Rg_def_d hs D σ Φ := by
  haveₛ⟨_,_,_,_,_,ht,vx⟩ := layer.initial
  have wx := vx _ ((ht _).mp layer.wide).1
  cases g with
  | one =>
    haveₛ⟨T,tx,hit⟩ := layer.theory.unfold_l.2.1.2 _ layer.wide ω wx
    haveₛ⟨w,key⟩ := pc_triple_exists_l k ω ω T
    exact Rs_def_d.raise_l test (w := w) ⟨ω,layer.wide,ω,wx,T,tx,hit,key⟩
  | step _ _ E τ =>
    haveₛ⟨⟨_,stage⟩,next⟩ := prior
    haveₛ⟨_,_,_,_,_,height,sub⟩ := stage.layer.initial
    have low : M.MemberSubset τ X := fun _ h => sub _ ((height _).mp h).1
    haveₛ⟨W,graph,read⟩ := Rg_def_d.pack_l Z hw oa lx hs low wx test
    have ask := graph.verdict_l Z hw oa lx hs cl low next
      (layer.theory.unfold_l.2.1.2 _ layer.wide) wx layer.wide true
    exact rg_unpack_l Z oa lx hs wx (Ψ := fun t => M.mem t W) ask read

end YesMetaZFC.SetTheory.InnerModel
