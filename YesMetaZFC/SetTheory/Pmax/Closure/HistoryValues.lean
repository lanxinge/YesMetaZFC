import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity

/-! # 从完整末端历史读回临界点处的函数值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- κ 长实际历史末行中的 κ 值函数，在充分晚的旧临界点处，
    其值严格小于紧接阶段的临界点。回拉用原极限腿，取值用原尾嵌入。 -/
theorem cl_history_value_l {ω z c X R κ J P α T N G H l d Y S h q : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (a : Co_trans_history_d Z ω z c κ J α T N G H)
    (lα : M.mem l α) (lim : M.IsLimitOrdinal l) (ld : Rd_entry_d l d N)
    (dst : Smem_d I d Y S) (trY : M.TransitiveSet Y) (zq : It_map_d G z l q) (kq : Rd_entry_d κ l q)
    (hY : M.mem h Y) (hf : Fn0_d l l h) :
    ∃ F b, M.mem b l ∧ M.IsIncreasingOrdinalSequence I F α ∧
      (∀ i η, Rd_entry_d i η F ↔ M.mem i α ∧ ∃ p, It_map_d G z i p ∧ Rd_entry_d κ η p) ∧
      ∀ i j η ν, (b = i ∨ M.mem b i) → M.SuccessorOf j i → M.mem j l →
        Rd_entry_d i η F → Rd_entry_d j ν F → ∃ v, M.mem v ν ∧ Rd_entry_d η v h := by
  obtain_dep ⟨F,inc,reads,keep⟩ := co_history_regular_l Z hw a.diagram a.linear zero a.first root a.rows a.steps a.limits
  obtain_dep ⟨b,bl,f,u,bf,uh⟩ := a.limits l d Y S lα lim ld dst.1 h hY
  obtain_dep ⟨c₀,D,V,bc,trD,sm⟩ := a.rows b (a.diagram.order.ordinal.transitive l lα b bl)
  have uD := (a.diagram.elementary b l f c₀ D V d Y S bf bc ld sm.1 dst.1).1.1.input_mem_of_pairMember uh
  refine_pack ⟨F,b,bl,inc,reads,?_⟩
  intro i j η ν bi sj jl iη jν
  have ij := sj.predecessor_mem
  have jα := a.diagram.order.ordinal.transitive l lα j jl
  have iα := a.diagram.order.ordinal.transitive j jα i ij
  have bj : M.mem b j := bi.elim (fun eq => eq.symm ▸ ij) ((lim.1.mem jl).transitive i ij b)
  obtain_dep ⟨g,bg⟩ := a.leg_l Z jα (.inr bj)
  obtain_dep ⟨t,jt⟩ := a.leg_l Z lα (.inr jl)
  obtain_dep ⟨d',Y',S',jd,tr,md⟩ := a.rows j jα
  have bgm := a.diagram.elementary b j g c₀ D V d' Y' S' bg bc jd sm.1 md.1
  have jtm := a.diagram.elementary j l t d' Y' S' d Y S jt jd ld md.1 dst.1
  have bfm := a.diagram.elementary b l f c₀ D V d Y S bf bc ld sm.1 dst.1
  obtain_dep ⟨v,vY,uv⟩ := bgm.1.1.2.2 u uD
  obtain_dep ⟨h',_,vh'⟩ := jtm.1.1.2.2 v vY
  have vh : Rd_entry_d v h t := (bfm.1.1.1.2 u h' h (a.diagram.comp b j l g t f bg jt bf u v h' uv vh') uh) ▸ vh'
  obtain_dep ⟨_,p,zp,kν⟩ := (reads j ν).mp jν
  have νY := (a.diagram.elementary z j p c X R d' Y' S' zp a.first jd root.model.1 md.1).1.1.output_mem_of_pairMember kν
  obtain_dep ⟨s,_,νs⟩ := jtm.1.1.2.2 ν νY
  have qm := a.diagram.elementary z l q c X R d Y S zq a.first ld root.model.1 dst.1
  have νl : Rd_entry_d ν l t := (qm.1.1.1.2 κ s l (a.diagram.comp z j l p t q zp jt zq κ ν s kν νs) kq) ▸ νs
  have vf := (jtm.function_l Z hw tr trY md dst νl νl vh).mpr hf
  have ην := inc.2 i iα j jα ij η ν iη jν
  obtain_dep ⟨x,xν,ηx⟩ := vf.2.1 η ην
  have ηη := keep j l t ν η jt jν ην
  have xx := keep j l t ν x jt jν xν
  exact ⟨x,xν,(jtm.entry_l Z hw tr trY md dst ηη xx vh).mp ηx⟩

end YesMetaZFC.SetTheory.Pmax
