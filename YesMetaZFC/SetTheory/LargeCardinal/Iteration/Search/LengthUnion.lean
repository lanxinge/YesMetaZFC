import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.BranchSupremum

/-! # 行长上确界在有限基闭包内计算
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {R d P x b δ A V D F p L Q W N ξ : M.Domain}

/-- 取两次值域读出所有 ⟨L,F⟩，把它们按 F 分纤维，再取两次并。
这正是活动行长度的上确界。只用有限基闭性，填充行自动消失。 -/
theoremₛ itp_delta_mem_l (k : M.Models KP) (cl : Rd_closed_d N) (rn : M.mem R N) :
    ∃ δ, M.mem δ N ∧ Itp_delta_d R δ := by
  haveₛ⟨P,pn,pay⟩ := cl.exists_l k .range rn rn rn
  haveₛ⟨Q,qn,pair⟩ := cl.exists_l k .range pn pn pn
  haveₛ⟨W,wn,rows⟩ := cl.exists_l k .range qn qn qn
  haveₛ⟨A,an,fibers⟩ := cl.exists_l k .fibers qn wn qn
  haveₛ⟨D,dn,dom⟩ := cl.exists_l k .union an an an
  haveₛ⟨δ,mem,un⟩ := cl.exists_l k .union dn dn dn
  refine ⟨δ,mem,fun x => (un x).trans ?_⟩
  constructor
  · rintro ⟨L,ld,xl⟩
    haveₛ⟨V,va,lv⟩ := (dom _).mp ld
    haveₛ⟨F,_,read⟩ := (fibers _).mp va
    haveₛ⟨b,lbf,bq⟩ := (read _).mp lv
    haveₛ⟨d,p,dp,pp⟩ := (pair _).mp bq
    haveₛ⟨ξ,xi⟩ := (pay _).mp pp
    exact ⟨ξ,L,⟨p,d,F,xi,b,dp,lbf⟩,xl⟩
  rintro ⟨ξ,L,⟨p,d,F,xp,b,tag,key⟩,xl⟩
  have edge : Rd_entry_d L F Q := ⟨b,key,(pair _).mpr ⟨d,p,tag,(pay _).mpr ⟨ξ,xp⟩⟩⟩
  haveₛ⟨V,val⟩ := rd_fun_exists_l k .fiber Q F Q
  exact ⟨L,(dom _).mpr ⟨V,(fibers _).mpr ⟨F,(rows _).mpr ⟨L,edge⟩,val⟩,(val _).mpr edge⟩,xl⟩

end YesMetaZFC.SetTheory.LargeCardinal
