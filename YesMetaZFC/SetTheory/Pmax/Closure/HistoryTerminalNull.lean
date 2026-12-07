import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive

/-! # 普通迭代末像在旧临界点处排除零集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在同一普通历史中，源零集的末像避开每个拥有原后继步的源临界点。
    证明用原后继滤子的正性和同一条末腿的种子读取式。 -/
theorem cl_history_terminal_null_l {ω z c X R k J P α T N G H β κ p f Jβ A B : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (root : Co_row_d Z ω c X R k J P)
    (h : Co_trans_history_d Z ω z c k J α T N G H) (kα : M.mem κ α)
    (lim : M.IsLimitOrdinal κ) (βκ : M.mem β κ)
    (zp : It_map_d G z β p) (kp : Rd_entry_d k β p)
    (pj : Rd_entry_d J Jβ p) (bf : It_map_d G β κ f) (AB : Rd_entry_d A B f)
    (AJ : M.mem A Jβ) :
    ¬ M.mem β B := by
  obtain_dep ⟨s,ss⟩ := KP.exists_successor K β
  have sκ : M.mem s κ := by
    obtain_dep ⟨t,tκ,βt⟩ := lim.2.2 β βκ
    have st : M.MemberSubset s t := fun x xs =>
      ((ss x).mp xs).elim ((lim.1.mem tκ).transitive β βt x)
        (fun eq => (Z.1.eq_of_same_members x β eq).symm ▸ βt)
    exact ordinal_down_l K (KP.successor_isOrdinal K (lim.1.mem βκ) ss) lim.1 st tκ
  have sα := h.diagram.order.ordinal.transitive κ kα s sκ
  have βα := h.diagram.order.ordinal.transitive κ kα β βκ
  obtain_dep ⟨d,Y,S,bd,tr,src⟩ := h.rows β βα
  obtain_dep ⟨e,V,W,se,tv,dst⟩ := h.rows s sα
  have pm := h.diagram.elementary z β p c X R d Y S zp h.first bd root.model.1 src.1
  obtain_dep ⟨a,J',P',ka,jp,pp,row⟩ := root.image_l Z hw tr src pm
  have ea := pm.1.1.1.2 k a β ka kp
  have eJ := pm.1.1.1.2 J J' Jβ jp pj
  subst a J'
  have aY := tr Jβ row.ideal_mem A AJ
  have mem := smem_member_l I src.1 src.2
  have ab : M.MemberSubset A β := by
    intro x xa
    exact (mem ⟨x,tr A aY x xa⟩ ⟨β,row.kappa_mem⟩).mp
      (row.ideal.1.1 ⟨A,aY⟩ ((mem ⟨A,aY⟩ ⟨Jβ,row.ideal_mem⟩).mpr AJ)
        ⟨x,tr A aY x xa⟩ ((mem ⟨x,tr A aY x xa⟩ ⟨A,aY⟩).mpr xa))
  have ap := (row.power A).mpr ⟨aY,ab⟩
  have βs := h.linear β s sα ss.predecessor_mem
  have sk := h.linear s κ kα sκ
  obtain_dep ⟨g,bg⟩ := h.diagram.map_l Z βs
  obtain_dep ⟨F,sU,_,seed⟩ := co_history_terminal_filter_l Z hw h.diagram h.linear zero h.first root h.rows
    h.steps h.limits β s κ p f β P' ss zp bf βs sk kp pp
  obtain_dep ⟨U',sU',step⟩ := h.steps.2 s β sα ss
  have eu := h.steps.1.2 s U' F sU' sU
  subst U'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,raw,_,_,_,_,_⟩ := step p β Jβ d Y S e V W g zp kp pj bd src.1 se dst.1 bg
  have avoid := (co_pos_generic_props_l Z tr src row.kp row.kappa_mem row.power_mem row.ideal_mem
    row.power row.ideal row.normal raw).2.2
  exact fun bB => avoid A ((seed A B ap AB).mp bB) AJ

end YesMetaZFC.SetTheory.Pmax
