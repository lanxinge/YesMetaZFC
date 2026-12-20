import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveCritical

/-! # 提升在共同正则点以下有闭无界多个不动点

取原临界列的不动点。计数保证 j* 在 θ 以下取值，故可再取其闭包点。
在两者的交上，截断所得的共尾性把闭包点提升为真正的不动点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ μ τ d X U T V R η L a W N j Ξ : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
  (run : Dj_iterate_d k d X U θ θ T V) (mt : M.mem μ θ) (size : M.CardinalLessOrEqual I X μ)
  (t : Dj_collapse_m k R η L a W N j Ξ) (sub : M.MemberSubset Ξ T)
  (tw : M.MemberSubset θ W) (et : M.mem η θ) (tt : M.mem τ θ)
  (coords : ∀ ⦃v e⦄, M.mem v η → Rd_entry_d v e j → M.MemberSubset e τ)
include hw wt reg run mt size t sub tw et tt coords

theoremₛ Dj_collapse_m.fixed_club_l :
    ∃ E, Oc_club_d θ E ∧ ∀ i, M.mem i E → Rd_entry_d i i t.g := by
  obtain_dep ⟨A,ca,small⟩ := run.small_club_l C hw wt reg mt size
  obtain_dep ⟨B,cb,tail⟩ := oc_tail_club_l k reg.isLimitOrdinal et
  obtain_dep ⟨D,cd,both⟩ := oc_inter_club_l I Z hw wt reg ca cb
  have ot := reg.isCardinal.1
  have good i (id' : M.mem i D) : ∃ b, Rd_entry_d i b t.g ∧ M.mem b θ ∧
      ∀ z, M.mem z b → ∃ u w, M.mem u i ∧ Rd_entry_d u w t.g ∧ M.mem z w := by
    obtain ⟨ia,ib⟩ := (both i).mp id'
    obtain ⟨it,ei⟩ := (tail i).mp ib
    obtain_dep ⟨P,H,early,ν,nt,sz⟩ := small i ia
    obtain_dep ⟨b,_,edge⟩ := t.map.inject.1.2.2 i (tw i it)
    exact ⟨b,edge,t.critical_l C hw wt reg run sub it early ((ot.mem it).transitive η ei)
      edge tt coords nt sz⟩
  -- 任意低序数先以上面的一个临界点为界。
  let j' := t.g
  obtainₛ f,res := ⟪j' ↾ θ⟫ using I
  have ff := res.isSetFunctionFromTo t.map.inject.1 tw
  have fn : Fn0_d θ θ f := by
    refine (fn0_of_function_l k ff).retarget_l ?_
    intro x y xy
    obtain ⟨xt,e⟩ := (res.2 x y).mp xy
    obtain_dep ⟨i,id',xi⟩ := cd.2 x xt
    obtain_dep ⟨b,edge,bt,_⟩ := good i id'
    exact ot.transitive b bt y (t.mem_l Z e edge xi)
  obtain_dep ⟨H,ch,closed⟩ := oc_fn_club_l I Z hw wt reg fn
  obtain_dep ⟨E,ce,read⟩ := oc_inter_club_l I Z hw wt reg cd ch
  refine ⟨E,ce,fun i ie => ?_⟩
  obtain ⟨id',ih⟩ := (read i).mp ie
  obtain ⟨it,li,cl⟩ := (closed i).mp ih
  obtain_dep ⟨b,edge,_,cof⟩ := good i id'
  have le := t.map.ordinal_le_l Z (ja_value_trans_l (ZF.models_kpi_l Z) t.family.level) edge li.1
  have back : M.MemberSubset b i := by
    intro z zb
    obtain_dep ⟨u,w,ui,uw,zw⟩ := cof z zb
    have wi := cl u w ui ((res.2 u w).mpr ⟨ot.transitive i it u ui,uw⟩)
    exact li.1.transitive w wi z zw
  have eq := Z.1.eq_of_same_members b i fun z => ⟨back z,le z⟩
  exact eq ▸ edge

end YesMetaZFC.SetTheory.InnerModel
