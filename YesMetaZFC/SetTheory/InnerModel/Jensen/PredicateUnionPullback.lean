import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUnionColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumCardinal

/-! # 用固定列收回低级投射处的整表 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R f i a b A V t h D p u α E B Q T : M.Domain}
variable {W G σ θ K z q n w : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (lim : M.IsLimitOrdinal σ)
    (lev : Rth_level_d k ω c X θ n D σ) (px : M.mem p X)
    (tab : Rth_table_d k ω c X θ n σ p T)
include Z hw ot lim lev px tab

/-- 整张极限表是前面一切实际有记录的同参数真初段的并。 -/
theoremₛ Rth_table_d.union_l (z : M.Domain) :
    M.mem z T ↔ ∃ b, M.mem b σ ∧ ∃ Q, M.mem Q X ∧ Rth_at_d D b p Q ∧ M.mem z Q := by
  constructor
  · intro h
    have scope := ((tab.restrict_l Z hw ot (fun _ h => h) tab).mp h).2
    haveₛ⟨i,is',bound⟩ := scope.bounded_l Z hw lim
    haveₛ⟨Q,qx,hit⟩ := lev.unfold_l.2.1.2 _ is' _ px
    have small := ((lev.entry_l Z hw ot).mp hit).2.2.2
    exact ⟨i,is',Q,qx,hit,(small.restrict_l Z hw ot (lim.1.transitive _ is') tab).mpr ⟨h,bound⟩⟩
  rintro ⟨b,bs,Q,_,hit,zq⟩
  have small := ((lev.entry_l Z hw ot).mp hit).2.2.2
  exact ((small.restrict_l Z hw ot (lim.1.transitive _ bs) tab).mp zq).1

/-- 若高一行在 σ 有全部表，就能从一个固定列读回本行 σ 表。
这里只需要小载体对基本运算封闭，从未把解释谓词的截面当作参数。 -/
theoremₛ Rth_table_d.pull_union_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (sx : M.MemberSubset σ X)
    (next : Rth_next_d k ω c X θ D σ G) (full : Rth_full_d X G σ)
    (sub : M.MemberSubset T V) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f V σ) :
    M.mem T X := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  haveₛ⟨t,tx,query⟩ := rth_union_query_l Z hw tr cl (ja_nat_subset_l Z hw lx px) hs
  haveₛ⟨a,ax,pair⟩ := cl.pair_l k px fx
  haveₛ⟨W,wx,at'⟩ := full a ax
  haveₛ⟨E,ex,read⟩ := cl.exists_l k .fiber wx tx wx
  refine ja_preimage_mem_l Z oa lx fx ex fun z => ?_
  constructor
  · intro zt
    haveₛ⟨i,is',zi⟩ := inj.1.2.2 z (sub _ zt)
    haveₛ⟨b,bs,Q,qx,hit,zq⟩ := (tab.union_l Z hw ot lim lev px z).mp zt
    haveₛ⟨u,tag⟩ := rd_quad_exists_l k a b p Q
    refine ⟨i,(read _).mpr ((query.next_l cl sx next at' lim.1 sx).mpr
      ⟨is',b,bs,p,px,Q,qx,hit,u,tag,?_⟩),zi⟩
    exact (rth_union_key_l tr ax (sx _ bs) px qx tag pair).mpr ⟨rfl,z,zq,zi⟩
  rintro ⟨i,ie,zi⟩
  haveₛ⟨_,b,bs,q,qx,Q,hq,hit,u,tag,yes⟩ := (query.next_l cl sx next at' lim.1 sx).mp ((read _).mp ie)
  haveₛ⟨eq,w,wq,wi⟩ := (rth_union_key_l tr ax (sx _ bs) qx hq tag pair).mp yes
  subst q
  obtain rfl := inj.2 w z i wi zi
  exact (tab.union_l Z hw ot lim lev px _).mpr ⟨b,bs,Q,hq,hit,wq⟩

end YesMetaZFC.SetTheory.InnerModel
