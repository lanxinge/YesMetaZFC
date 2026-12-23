import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionHeight
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # 有限元反射与 Woodin 基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e j d γ f g P i x a b r δ A n μ E B W N ξ : M.Domain}
variable {ν m : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 同一反射点 d 对任意 ν 都给出强性见证。先在 ν 和 Vν 的所有编号之上
取一张表，随后用这张表自己的超幂同时解释谓词并还原 Vν。 -/
theoremₛ Ek_code_d.strong_l (hw : M.IsOmega ω) (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (rank : V_d I δ X) (hered : H_d I δ X)
    (bij : M.IsSetBijectionFromTo I e δ X) (px : M.MemberSubset P X)
    (code : Ek_code_d ω δ e P A i r n m) (check : Ek_check_d ω δ X A) :
    ∃ d, M.mem d δ ∧ Wd_strong_d I ω δ X P d := by
  haveₛ⟨d,dd,ww,_,_,all⟩ := check
  haveₛ⟨f,inv,swap⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have od := reg.isCardinal.1
  refine ⟨d,dd,?_⟩
  intro ν nd
  haveₛ⟨W,level⟩ := ZF.v_exists_l I Z (od.mem nd)
  have wx := ZF.v_mem_l I Z level rank nd
  haveₛ⟨ξ,xd,small⟩ := ZF.hmem_size_l I Z ((hered _).mp wx)
  obtainₛ r,res := ⟪f ↾ W⟫ using I
  have fr := res.isSetFunctionFromTo inv.1.1 (v_transitive_l I rank _ wx)
  haveₛ⟨γ,gd,bound⟩ := ZF.ord_range_bound_l I Z reg xd small fr
  have cover x (xw : M.mem x W) : ∃ a, M.mem a γ ∧ Rd_entry_d a x e := by
    haveₛ⟨a,ag,xa⟩ := bound.2.2 _ xw
    exact ⟨a,ag,(swap _ _).mp ((res.2 _ _).mp xa).2⟩
  obtain ⟨b,bd,gb,nb⟩ : ∃ b, M.mem b δ ∧ M.mem γ b ∧ M.mem ν b := by
    rcases od.compare_eq_l Z.1 gd nd with rfl | gn | ng
    · haveₛ⟨b,bd,gb⟩ := reg.isLimitOrdinal.2.2 _ gd
      exact ⟨b,bd,gb,gb⟩
    · haveₛ⟨b,bd,nb⟩ := reg.isLimitOrdinal.2.2 _ nd
      exact ⟨b,bd,(od.mem bd).transitive _ nb _ gn,nb⟩
    haveₛ⟨b,bd,gb⟩ := reg.isLimitOrdinal.2.2 _ gd
    exact ⟨b,bd,gb,(od.mem bd).transitive _ gb _ ng⟩
  haveₛ⟨μ,md,bm,_,_,E,_,row⟩ := all _ bd
  have low := (od.mem md).transitive _ bm
  haveₛ⟨N,j,lift⟩ := row.ultrapower_l CM hw reg rank ww md
  haveₛ⟨nx,dn⟩ := lift.height_l Z reg.isLimitOrdinal rank hered md
  haveₛ⟨B,_,fin,emb⟩ := lift.predicate_l CM wd reg rank hered px
  haveₛ⟨g,fg,total,rel⟩ := lift.match_l CM reg rank hered wd md row fin bij.1.1 code
  haveₛ⟨wn,same⟩ := rel.collapse_l k (od.mem md) (low _ gb) bij.1.1 (od.transitive _ gd)
    fg total (v_transitive_l I level) cover
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,edge,_⟩ := lift.data
  haveₛ⟨l,crit,sub⟩ := edge.critical
  exact ⟨N,B,j,W,l,edge.target,nx,dn,level,wn,emb,crit,sub _ (low _ nb),same⟩

/-- 后继层塔上的有限元反射二择。若无失败关系，先恢复正则、强极限和
Vδ 本身，再对每个外部谓词编码一次，得到库中完整的 Woodin 定义。 -/
theoremₛ Ek_tower_d.woodin_l (tower : Ek_tower_d ω δ X) :
    Ek_failure_d ω δ X ∨ Woodin_d I δ := by
  rcases tower.rank_l CM with bad | ⟨wd,reg,strong,rank⟩
  · exact .inl bad
  by_cases fail : Ek_failure_d ω δ X
  · exact .inl fail
  have hw := tower.omega
  have hered := ZFC.inaccessible_hereditary_l I CM hw wd reg strong rank
  haveₛ⟨e,bij⟩ := ZFC.inaccessible_enumeration_l I CM hw wd reg strong rank
  refine .inr ⟨ω,X,hw,wd,reg,strong,rank,?_⟩
  intro P px
  haveₛ⟨A,i,r,n,m,code⟩ := ek_code_l Z hw δ P bij.1.1.1
  exact code.strong_l CM hw wd reg rank hered bij px
    (Classical.byContradiction fun no => fail ⟨A,code.words,no⟩)

end YesMetaZFC.SetTheory.LargeCardinal
