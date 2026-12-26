import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelTotality
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelSubstitution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeOperations

/-! # 正次数外部函数图的移位与限制
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d' f f' g i x y a b A n z h F u : M.Domain}
variable {v w m B B' G K C l : M.Domain}

/-- f' 按同一正次数定义求值，但其实际定义域 C 允许缩到原域之像的一部分。 -/
def Rj_graph_d {Jp : kpair_convention_l.Interpretation M}
    (sx : Spred_d Jp c X A R) (sy : Spred_d Jp e Y B S) (j : M.Domain) (g h : Ru_kind M)
    (C f f' : M.Domain) : Prop :=
  ∃ Ψ : M.Domain → M.Domain → Prop,
    Rj_def_d sx sy j g h (l := 2) (fun v => Rd_entry_d (v 0) (v 1) f) (fun v => Ψ (v 0) (v 1)) ∧
    ∀ u, M.mem u C → ∀ y, M.mem y Y → (Rd_entry_d u y f' ↔ Ψ u y)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

/-- 先移动源公式的全部参数。低级理论留给各自的模型寻找。 -/
theoremₛ Rj_lang_d.image_l (sy : Spred_d I e Y B S) (form : Ru_def_d sx g Φ) :
    ∃ Ψ, Rj_def_d sx sy j g h Φ Ψ := by
  cases g with
  | one =>
    haveₛ⟨Ψ,test⟩ := Rs_def_d.image_l Z lang.tx lang.ty lang.cx lang.map sy form
    exact ⟨Ψ,test.raise_l lang.ix lang.iy⟩
  | step _ _ _ _ =>
    haveₛ⟨F,first,val⟩ := form
    haveₛ⟨G,test⟩ := first.image_l Z lang.tx lang.ty lang.cx lang.map sy
    exact ⟨fun v => ∃ w, Rj_arg_d Y h w ∧ G (Fin.cases w v),F,G,test,val,fun _ _ => Iff.rfl⟩

/-- 即使源函数图本身不属于 X，也能在目标较小域 C 上收集出真正的函数图。
构造依赖的是全域上的存在唯一性，因而适用于目标新增的输入。 -/
theoremₛ Rj_trace_d.copy_l (hw : M.IsOmega ω) (trace : Rj_trace_d sx sy j g h a b)
    (ab : Rd_entry_d a b j) (cb : M.MemberSubset C b) (cy : M.mem C Y)
    (ly : Ra_level_d B' Y) (cl : Ra_closed_d B Y) (ready : Ru_ready_d k ω e Y d' h)
    (form : Ru_def_d sx g (n := 2) (fun v => Rd_entry_d (v 0) (v 1) f)) (fn : Fn0_d a X f) :
    ∃ f', Fn0_d C Y f' ∧ Ru_graph_d k ω e Y h f' ∧ Rj_graph_d sx sy j g h C f f' := by
  haveₛ⟨Ψ,test⟩ := lang.image_l Z sy form
  let F (x y : M.Domain) := Ψ (fun i => [x,y].get i)
  have edge : Rj_def_d sx sy j g h (l := 2)
      (fun v => Rd_entry_d (v 0) (v 1) f) (fun v => F (v 0) (v 1)) := by
    refine test.congr_l (fun _ _ => Iff.rfl) fun v _ => iff_of_eq (congrArg Ψ ?_)
    rowₛ
  have flip := edge.rename_l (fun i => ([1,0] : List (Fin 2)).get i)
  have values := trace.total_l Z lang hw ab flip fn (Ψ := fun y u => F u y)
  obtain ⟨_,ob,lev⟩ := ly
  haveₛ⟨f',fn',graph,read⟩ := ready.function_l Z hw ob lev sy cl cy
    (Φ := fun y u => F u y) (Ψ := fun y u => F u y) (flip.def_l lang.map.inject.1).2
    (fun u uc => values u (cb u uc))
  refine ⟨f',fn',graph,F,edge,fun u uc y yy => ⟨read u y,fun ok => ?_⟩⟩
  haveₛ⟨z,zy,uz⟩ := fn'.2.1 _ uc
  haveₛ⟨_,_,_,only⟩ := values u (cb u uc)
  exact (((only z zy).mp (read u z uz)).trans ((only y yy).mp ok).symm) ▸ uz

end YesMetaZFC.SetTheory.InnerModel
