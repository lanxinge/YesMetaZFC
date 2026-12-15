import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredStart

/-! # 在同一有界 Woodin 序列保留下层双树坍缩的基数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 取原序列的后继指标，第一项留作双树反射的较小 Woodin。
删去首项后仍是同一个可测界下的实际递增 ω 序列。 -/
theoremₛ nm_woodin_tail_l {ω A κ} (hw : M.IsOmega ω)
    (seq : Wd_sequence_d I ω A) (fn : M.IsSetFunctionFromTo I A ω κ) :
    ∃ F o K α V, Wd_sequence_d I ω F ∧ M.IsSetFunctionFromTo I F ω κ ∧
      (∀ x, ¬ M.mem x o) ∧ Rd_entry_d o K F ∧
      M.IsUncountableCardinal I ω K ∧ Woodin_d I α ∧ V_d I α V ∧ M.mem ω V ∧ M.mem α K := by
  let kp := ZF.modelsKP Z
  letₛ s := ⟪i ∈ ω ↦ j ∈ ω | Formula.satisfies_isSuccessor_iff(j, i)⟫ using I with fs, read
  case total => exact fun i hi => (hw.1.2 i hi).imp fun j h => h.1
  case unique => exact fun i _ j l ij il => Structure.SuccessorOf.eq Z.1 ij il
  case bound =>
    intro i j hi ij
    obtain_dep ⟨l,ls,hl⟩ := hw.1.2 i hi
    exact ls.eq Z.1 ij ▸ hl
  obtain_dep ⟨F,fF,rf⟩ := ZF.exists_compositionFunction Z I fs fn
  have wc i x (ix : Rd_entry_d i x F) : Woodin_d I x := by
    obtain_dep ⟨_,j,ij,jx⟩ := (rf i x).mp ix
    balance [seq.woodin]
  have inc i j x y (ij : M.mem i j) (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y F) : M.mem x y := by
    obtain_dep ⟨ih,k,ik,kx⟩ := (rf i x).mp ix
    obtain_dep ⟨jh,l,jl,ly⟩ := (rf j y).mp jy
    have sk := ((read i k).mp ik).2
    have sl := ((read j l).mp jl).2
    have kh := fs.output_mem_of_pairMember ik
    have lh := fs.output_mem_of_pairMember jl
    have kl := ordinal_down_l kp (hw.members_areOrdinals kp k kh) (hw.members_areOrdinals kp l lh)
      (fun z hz => ((sk z).mp hz).elim
        (fun h => (hw.members_areOrdinals kp j jh).transitive i ij z h)
        (fun h => (Z.1.eq_of_same_members z i h).symm ▸ ij)) sl.predecessor_mem
    balance [seq.increasing]
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨n,hn,on⟩ := fs.2.2 o ho
  have sc := ((read o n).mp on).2
  obtain_dep ⟨α,K,V,oα,nK,_,αK,_,_,_,_⟩ := seq.successor_l I Z hw ho sc
  have wdα := seq.woodin o α oα
  obtain_dep ⟨ω₀,V₀,hw₀,wα,_,_,rα,_⟩ := id wdα
  obtain_dep ⟨ω₁,_,hw₁,wK,_,strong,_,_⟩ := seq.woodin n K nK
  obtain_dep rfl := (hw₀.eq_l Z.1 hw).symm
  obtain_dep rfl := (hw₁.eq_l Z.1 hw).symm
  exact_pack ⟨F,o,K,α,V₀,⟨fF.1,fF.2.1,wc,inc⟩,fF,empty,(rf o K).mpr ⟨ho,n,on,nK⟩,
    ⟨strong.1,wK⟩,wdα,rα,ZF.v_ordinal_mem_l I Z rα wα,αK⟩

end YesMetaZFC.SetTheory.LargeCardinal
