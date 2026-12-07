import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredStart

/-! # 在同一有界 Woodin 序列保留下层双树坍缩的基数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 取原序列的后继指标，第一项留作双树反射的较小 Woodin。
删去首项后仍是同一个可测界下的实际递增 ω 序列。 -/
theorem nm_woodin_tail_l {ω A κ : M.Domain} (hw : M.IsOmega ω)
    (seq : Wd_sequence_d I ω A) (fn : M.IsSetFunctionFromTo I A ω κ) :
    ∃ F o K α V, Wd_sequence_d I ω F ∧ M.IsSetFunctionFromTo I F ω κ ∧
      (∀ x, ¬ M.mem x o) ∧ Rd_entry_d o K F ∧
      M.IsUncountableCardinal I ω K ∧ Woodin_d I α ∧ V_d I α V ∧ M.mem ω V ∧ M.mem α K := by
  let kp := ZF.modelsKP Z
  let φ : BinarySchema 0 := {code := closedₛ KP.succ0_m .newest (.bound 1)}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat i j : φ.denote ρ i j ↔ M.SuccessorOf j i := readₛ KP.succ0_sat_l Z.1 ..
  obtain_dep ⟨s,fs,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
    (fun i hi => (hw.1.2 i hi).imp fun j h => (sat i j).mpr h.1)
    (fun i _ j l ij il => Structure.SuccessorOf.eq Z.1 ((sat i j).mp ij) ((sat i l).mp il))
    (fun i j hi ij => by
      obtain_dep ⟨l,ls,hl⟩ := hw.1.2 i hi
      exact ls.eq Z.1 ((sat i j).mp ij) ▸ hl)
  obtain_dep ⟨F,fF,rf⟩ := ZF.exists_compositionFunction Z I fs fn
  have wc i x (ix : Rd_entry_d i x F) : Woodin_d I x := by
    obtain_dep ⟨_,j,ij,jx⟩ := (rf i x).mp ix
    exact seq.woodin j x jx
  have inc i j x y (ij : M.mem i j) (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y F) : M.mem x y := by
    obtain_dep ⟨ih,k,ik,kx⟩ := (rf i x).mp ix
    obtain_dep ⟨jh,l,jl,ly⟩ := (rf j y).mp jy
    have sk := (sat i k).mp ((read i k).mp ik).2
    have sl := (sat j l).mp ((read j l).mp jl).2
    have kh := fs.output_mem_of_pairMember ik
    have lh := fs.output_mem_of_pairMember jl
    have kl := ordinal_down_l kp (hw.members_areOrdinals kp k kh) (hw.members_areOrdinals kp l lh)
      (fun z hz => ((sk z).mp hz).elim
        (fun h => (hw.members_areOrdinals kp j jh).transitive i ij z h)
        (fun h => (Z.1.eq_of_same_members z i h).symm ▸ ij)) sl.predecessor_mem
    exact seq.increasing k l x y kl kx ly
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨n,hn,on⟩ := fs.2.2 o ho
  have sc := (sat o n).mp ((read o n).mp on).2
  obtain_dep ⟨α,K,V,oα,nK,_,αK,_,_,_,_⟩ := seq.successor_l I Z hw ho sc
  obtain_dep ⟨ω₀,V₀,hw₀,wα,_,_,rα,_⟩ := seq.woodin o α oα
  obtain_dep ⟨ω₁,_,hw₁,wK,_,strong,_,_⟩ := seq.woodin n K nK
  have eq (w : M.Domain) (h : M.IsOmega w) := Z.1.eq_of_same_members w ω (fun x =>
    ⟨h.2 ω hw.1 x,hw.2 w h.1 x⟩)
  exact_pack ⟨F,o,K,α,V₀,⟨fF.1,fF.2.1,wc,inc⟩,fF,empty,(rf o K).mpr ⟨ho,n,on,nK⟩,
    ⟨strong.1,eq ω₁ hw₁ ▸ wK⟩,seq.woodin o α oα,rα,
    ZF.v_ordinal_mem_l I Z rα (eq ω₀ hw₀ ▸ wα),αK⟩

end YesMetaZFC.SetTheory.LargeCardinal
