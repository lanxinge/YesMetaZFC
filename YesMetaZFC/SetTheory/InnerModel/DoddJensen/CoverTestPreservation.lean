import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestNext

/-! # 从逐点真值到高一级的常值保持

m 级项作为代表时，任意代表参数上的逐点搬运可进行到 m 级。再多作一次
最小搜索时只比较常值输入。目标存在成功者就能在源侧的一行读出成功者，
源侧的最小成功者再以常值代表送回目标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_target_m
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r b β P i G H S T F D : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_test_m k ω R η L a X Y N r} (t : Dj_target_m h)
  (ob : M.IsOrdinal b) (ly : Ja_value_d R b t.U)
  (oβ : M.IsOrdinal β) (ord : Ra_order_value_d R β t.U P)
include ob ly oβ ord

/-- 任意代表参数上的逐点保持。归纳命题由背景模型内的集合公式给出。 -/
theoremₛ grade_l (src : Ra_grade_d k ω R X h.O i G H) (dst : Ra_grade_d k ω R t.U P i S T)
    (low : M.MemberSubset i h.m) : Dj_tracks_d η X h.Ξ r t.F t.B G S := by
  let Ξ := h.Ξ
  let O := h.O
  let U := t.U
  let m := h.m
  let B := t.B
  let F := t.F
  apply h.omega.induction (fun j => ∀ g l s d, Ra_grade_d k ω R X O j g l → Ra_grade_d k ω R U P j s d →
    M.MemberSubset j m → Dj_tracks_d η X Ξ r F B g s) ?_ ?_ ?_ i src.unfold_l.1 G H S T src dst low
  · obtainₛ C,sep := ⟪j ∈ ω | ∀ g l s d, Ra_grade_d(ω,R,X,O,j,g,l) → Ra_grade_d(ω,R,U,P,j,s,d) →
      j ⊆ m → Dj_tracks_d(η,X,Ξ,r,F,B,g,s)⟫
    exact ⟨C,sep⟩
  · intro e empty _ _ _ _ left right _
    exact (t.los_l Z).flag_l Z h.index h.order ob ly oβ ord (left.zero_l empty) (right.zero_l empty)
  intro j _ ih l jl g u s v left right lm
  obtain_dep ⟨g',u',a',first⟩ := left.prev_l h.omega jl
  obtain_dep ⟨s',v',b',second⟩ := right.prev_l h.omega jl
  have jm : M.mem j h.m := lm j jl.predecessor_mem
  have sub := (h.omega.members_areOrdinals k h.m h.grade.unfold_l.1).transitive j jm
  have step := ih g' u' s' v' a' b' sub
  have base := h.base_l Z
  have op := a'.operation_l Z h.omega base h.grade sub
  have eval := a'.evaluator_l Z h.omega base h.grade jm
  exact step.next_l Z op a'.functions_l.1 b'.functions_l.1 a'.unfold_l.2.1 b'.unfold_l.2.1
    ob ly oβ ord eval first second

/-- 再提升一级只需常值图的交换律。 -/
theoremₛ preserve_l (target : Ra_grade_d k ω R t.U P h.n F D) : Ra_comm_d t.g h.G F := by
  obtain_dep ⟨S,T,dst,jump⟩ := target.prev_l h.omega h.next
  have tr := t.grade_l Z ob ly oβ ord h.grade dst (fun _ e => e)
  have g := h.grade
  have base := h.base_l Z
  have ele := ((t.los_l Z).elementary_l Z).s0_l I
  have call : Dj_callable_d t.toDj_collapse_m h.S := t.call_l Z (ra_call_program_l k base g.functions_l.1) g.functions_l.1
  have eval := tr.evaluator_l Z (t.los_l Z) call g.functions_l.1 dst.functions_l.1 g.unfold_l.2.1 dst.unfold_l.2.1
  have pos : Dj_positive_d t.toDj_collapse_m h.T T := tr.pos_l Z (t.los_l Z) call
    g.functions_l.1 dst.functions_l.1 g.unfold_l.2.1 dst.unfold_l.2.1
  have cmp : Dj_compare_d t.toDj_collapse_m h.O P := (t.los_l Z).compare_l Z h.index h.order ob ly oβ ord
  have comm := eval.constant_l Z t.toDj_collapse_m g.functions_l.2 dst.functions_l.2
  apply ele.jump_l Z h.model t.model base.trans t.iso.transitive base.closed g.functions_l.2
    dst.functions_l.2 comm _ _ (ra_order_coherence_l K h.index h.order).2.1
    (ra_order_coherence_l K oβ ord).2.1 h.jump jump
  · exact fun _ _ _ _ xu yv => ele.order_l Z h.ordinal h.level ob ly h.index h.order oβ ord h.model t.model xu yv
  · exact fun _ _ _ => pos.minimum_l Z cmp (ra_order_coherence_l K h.index h.order).2.1
      (ra_order_coherence_l K oβ ord).2.1

end YesMetaZFC.SetTheory.InnerModel.Dj_target_m
