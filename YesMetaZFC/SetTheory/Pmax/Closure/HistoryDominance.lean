import YesMetaZFC.SetTheory.Pmax.Closure.HistoryClub
import YesMetaZFC.SetTheory.Pmax.Closure.HistoryValues
import YesMetaZFC.SetTheory.Pmax.Closure.SuccessorHeight

/-! # 实际泛型历史给出的规范函数支配 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在同一个工作模型截取共同 club 的尾段。临界点处的末函数值
    小于下一临界点，而后者严格低于当前行的规范序型。 -/
theorem cl_history_club_dominance_l
    {ω Ω z q P α T Q G H l b W V j e E L β p C h g : M.Domain}
    (wf : _root_.WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (Q₀ : Co_pmax_condition_d Z ω Ω z q)
    (root : Co_row_d Z ω Q₀.c Q₀.D Q₀.R Q₀.k.val Q₀.J.val P)
    (a : Co_trans_history_d Z ω z Q₀.c Q₀.k.val Q₀.J.val α T Q G H)
    (hα : M.SuccessorOf α l) (lim : M.IsLimitOrdinal l) (lb : Rd_entry_d l b Q)
    (trW : M.TransitiveSet W) (last : Smem_d I b W V) (zj : It_map_d G z l j) (κl : Rd_entry_d Q₀.k.val l j)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP) (lE : M.mem l E)
    (cE : M.mem C E) (club : Oc_club_d l C)
    (aligned : ∀ i, M.mem i C →
      (∃ f, It_map_d G z i f ∧ Rd_entry_d Q₀.k.val i f) ∧
      ∀ d Y S, Rd_entry_d i d Q → M.TransitiveSet Y → Smem_d I d Y S →
        ∃ θ, (∀ x, M.mem x θ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧ Cl_otp_d i β p θ)
    (oβ : M.IsOrdinal β) (gf : Fn0_d l l g) (canon : Cl_canonical_d β p g)
    (hW : M.mem h W) (hf : Fn0_d l l h) :
    ∃ C', M.mem C' E ∧ Oc_club_d l C' ∧ ∀ i, M.mem i C' →
      ∃ x y, Rd_entry_d i x h ∧ Rd_entry_d i y g ∧ M.mem x y := by
  obtain_dep ⟨F,t,tl,inc,read,value⟩ := cl_history_value_l Z hw zero root a hα.predecessor_mem lim
    lb last trW zj κl hW hf
  let φ : Delta0UnarySchema 1 := {code := .mem 1 0,delta0 := .mem ..}
  let ρ : Env M 1 := ⟨fun _ => t,fun _ => t⟩
  obtain_dep ⟨C',c'E,cut⟩ := il_delta_separate_l Z srcE trE kE φ ρ (fun _ => trE l lE t tl) cE
  have spec i : M.mem i C' ↔ M.mem i C ∧ M.mem t i := cut i
  have use : Oc_club_d l C' := by
    refine ⟨⟨fun i hi => club.1.1 i ((spec i).mp hi).1,fun i il acc => ?_⟩,fun i il => ?_⟩
    · have iC := club.1.2 i il
        ⟨acc.1.imp (fun k h => ⟨h.1,((spec k).mp h.2).1⟩),
          fun k hk => (acc.2 k hk).imp (fun j h => ⟨h.1,h.2.1,((spec j).mp h.2.2).1⟩)⟩
      obtain_dep ⟨k,ki,kC'⟩ := acc.1
      exact (spec i).mpr ⟨iC,(lim.1.mem il).transitive k ki t ((spec k).mp kC').2⟩
    · rcases lim.1.wellOrder.linear.compare i il t tl with eq | it | ti
      · obtain_dep ⟨v,vC,tv⟩ := club.2 t tl
        exact ⟨v,(spec v).mpr ⟨vC,tv⟩,(Z.1.eq_of_same_members i t eq).symm ▸ tv⟩
      · obtain_dep ⟨v,vC,tv⟩ := club.2 t tl
        exact ⟨v,(spec v).mpr ⟨vC,tv⟩,(lim.1.mem (club.1.1 v vC)).transitive t tv i it⟩
      · obtain_dep ⟨v,vC,iv⟩ := club.2 i il
        exact ⟨v,(spec v).mpr ⟨vC,(lim.1.mem (club.1.1 v vC)).transitive i iv t ti⟩,iv⟩
  refine ⟨C',c'E,use,fun i hi => ?_⟩
  obtain_dep ⟨iC,ti⟩ := (spec i).mp hi
  have il := club.1.1 i iC
  have iα := (hα i).mpr (.inl il)
  obtain_dep ⟨v,vl,iv⟩ := lim.2.2 i il
  obtain_dep ⟨k,ok,sk⟩ := KP.ordinal_successor_l K (lim.1.mem il)
  have kl := ordinal_down_l K ok lim.1
    (fun x xk => ((sk x).mp xk).elim (fun xi => (lim.1.mem vl).transitive i iv x xi)
      (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ iv)) vl
  have kα := (hα k).mpr (.inl kl)
  obtain_dep ⟨⟨f,zf,κi⟩,otype⟩ := aligned i iC
  obtain_dep ⟨d,X,R,id,trX,src⟩ := a.rows i iα
  obtain_dep ⟨u,Y,S,ku,trY,dst⟩ := a.rows k kα
  obtain_dep ⟨s,is⟩ := a.leg_l Z kα (.inr sk.predecessor_mem)
  obtain ⟨ν,kν⟩ := (inc.1.1.2.2 k).mp kα
  obtain_dep ⟨_,r,zr,κν⟩ := (read k ν).mp kν
  have νX := co_history_successor_height_l Z wf hw Q₀ root a sk id ku src dst trX trY zf is zr κi κν
  obtain_dep ⟨x,xν,ix⟩ := value i k i ν (.inr ti) sk kl ((read i i).mpr ⟨iα,f,zf,κi⟩) kν
  obtain_dep ⟨θ,ht,τ⟩ := otype d X R id trX src
  obtain_dep ⟨y,_,iy⟩ := gf.2.1 i il
  obtain_dep ⟨A,R',g₀,τ₀⟩ := τ
  obtain_dep ⟨B,S',g₁,τ₁⟩ := canon i y iy
  have eq := cl_slice_unique_l K (ZF.separates_l Z) τ₀ τ₁
  have νθ := (ht ν).mpr ⟨νX,inc.1.2 k kα ν kν⟩
  exact ⟨x,y,ix,iy,eq ▸ (cl_slice_ordinal_l K oβ τ₀).transitive ν νθ x xν⟩

end YesMetaZFC.SetTheory.Pmax
