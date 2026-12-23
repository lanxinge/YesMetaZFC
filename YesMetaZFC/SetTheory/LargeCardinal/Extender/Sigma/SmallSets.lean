import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Theory

/-! # 低界以下的每个集合都有零次代表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P x y a b r V n z t h H : M.Domain}
variable {D F q p u v β E B J L Q s T U G T' σ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 商中的集合只要包含在投射层某个元素的常值像内，就有零次代表。
使用 t ↦ f(t) ∩ T，在支撑上测度一地保留原来的值。 -/
theoremₛ Eu_action_d.small_name_l (top : Ru_top_d k ω c X θ d n E σ kind)
    (lb : M.IsLimitOrdinal β) (lv : InnerModel.Ja_value_d C β V) (ht : Ra_height_d σ V)
    (vx : M.MemberSubset V X) (tv : M.mem T V)
    (tt : Rd_entry_d T T' j) (xy : M.mem x Y) (bound : M.MemberSubset x T') :
    ∃ q, Eg_word_d ω X d L X q ∧ Rd_entry_d q x J := by
  have u1 := act.quot
  have hw := u1.source.omega
  haveₛ⟨_,_,oa,lx,old⟩ := u1.order
  have sep := u1.source.separates_l Z u1.measures oa lx old
  have src := ja_generated_source_l Z hw lb.1 lv ((ht _).mp top.low).1
  have ot := (top.height.nonempty_limit_l Z oa lx (vx _ tv)).1
  haveₛ⟨p,pg,px⟩ := u1.collapse.onto _ xy
  haveₛ⟨s,sd,cs⟩ := act.diagonal tt
  have large := (u1.raw.subset_l Z hw u1.measures sep u1.collapse px sd).mp bound
  haveₛ⟨n,a,f,tag,nw,inj,fp,name⟩ := (u1.raw.node p).mp pg
  haveₛ⟨D,dv,sp⟩ := src.space _ nw
  haveₛ⟨g,gx,fg,clip⟩ := top.prior.intersections_l Z hw oa lx u1.source.model u1.source.amenable ot top.layer.theory
    lb lv ht vx dv tv ((u1.source.pool _).mp fp) (name.at_l Z.1 sp)
  haveₛ⟨q,key⟩ := pc_triple_exists_l k n a g
  have nq : Eg_word_d ω X d L X q := ⟨n,a,g,key,nw,inj,gx,D,sp,fg⟩
  have gp := u1.source.internal_l Z _ gx
  have qg := (u1.raw.node q).mpr ⟨n,a,g,key,nw,inj,gp,D,sp,fg⟩
  haveₛ⟨y,_,qy⟩ := u1.collapse.function.2.1 _ qg
  have eq : y = x := by
    apply (u1.raw.equal_l Z hw u1.measures sep u1.collapse qy px).mpr
    apply (ew_cmp_iff_l true).mpr
    refine Ew_big_d.mono_l large fun e fe h v u qv pu => ?_
    haveₛ⟨t,ct,tu⟩ := (Ew_value_d.read_l tag).mp pu
    haveₛ⟨r,cr,rv⟩ := (Ew_value_d.read_l key).mp qv
    obtain rfl := cp0_unique_l Z.1 inj.1 fe ct cr
    exact Z.1.eq_of_same_members v u fun z =>
      (clip _ _ _ tu rv z).trans (and_iff_right_of_imp (h u T pu (cs e fe) z))
  exact ⟨q,nq,eq ▸ qy⟩

end YesMetaZFC.SetTheory.LargeCardinal
