import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Records
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveAmenability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 记录在行号层内的截面
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d γ P x y b r A V n z t h H D F p u : M.Domain}
variable {v w χ E B L Q K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 固定一个自然数标号。先在单行直积上截取谓词，再取值域，
即得去除标号后的任意给定截面。 -/
theoremₛ _root_.YesMetaZFC.SetTheory.InnerModel.Ra_closed_d.untag_l (n : Nat)
    (cl : Ra_closed_d H X) (tx : M.mem t X) :
    ∃ E, M.mem E X ∧ ∀ y, M.mem y E ↔ M.mem y t ∧ ∃ p, M.mem p H ∧ Ra_tag_d n X p y := by
  haveₛ⟨z,zx,num⟩ := cl.1.numeral_l k tx n
  haveₛ⟨u,ux,one⟩ := cl.1.exists_l k .pair zx zx zx
  haveₛ⟨D,dx,prod⟩ := ja_prod_l k cl.1 ux tx
  haveₛ⟨Q,part⟩ := ra_cut_exists_l k H D
  have qx := cl.2 D dx Q part
  haveₛ⟨E,ex,ran⟩ := cl.1.exists_l k .range qx qx qx
  refine ⟨E,ex,fun y => (ran y).trans ⟨?_,?_⟩⟩
  · rintro ⟨v,p,py,pq⟩
    obtain ⟨pd,ph⟩ := part.1 p pq
    haveₛ⟨w,wu,x,xt,wx⟩ := (prod p).mp pd
    obtain ⟨rfl,rfl⟩ := I.injective wx py
    have eq : w = z := ((one w).mp wu).elim id id
    exact ⟨xt,p,ph,z,zx,num,eq ▸ py⟩
  rintro ⟨yt,p,ph,w,_,nw,py⟩
  obtain rfl := num_unique_l Z.1 num nw
  exact ⟨z,p,py,part.2 _ ((prod p).mpr ⟨z,(one z).mpr (.inl rfl),y,yt,py⟩) ph⟩

/-- 在每条真正被记录的行上，标号 1 部分对行号层可截。
测试界小于行号时用片段出现高度，达到行号时直接使用早层本身。 -/
theoremₛ Eg_record_d.cuts_l (hw : M.IsOmega ω) (acc : Ra_acceptable_d k P L)
    (row : Eg_record_d k ω P L d F X) (tx : M.mem t X) :
    ∃ E, M.mem E X ∧ ∀ y, M.mem y E ↔ M.mem y t ∧ Rd_entry_d L y P := by
  haveₛ⟨A,χ,b,H,⟨γ,Y,j,r,S,idx,_,same,seq,fam⟩,⟨db,_,size,test⟩,act,read⟩ := row
  haveₛ⟨emb,fin,sub,hull⟩ := idx.recover_l Z hw
  haveₛ⟨og,lx,ly,_,crit,dc,cl,card,num,bound,_⟩ := idx
  have ol := card.2.1
  have acc' := acc.congr_l Z ol (ja_value_congr_l K ol lx (B := P) fun _ h => (same _ h).symm) same
  haveₛ⟨lim,ht,_,_,agree,C,E,lc,ce,xe⟩ :=
    hull.indexed_floor_l Z hw og ly lx acc' cl card num emb fin crit dc bound
  have trace := fam.trace_l Z seq X
  have amen : Ra_closed_d H X := by
    rcases test with rfl | cb
    · exact act.full_amenable_l Z hw lim lx ht og ly agree
        (ja_enumerable_l Z hw lim lx ht db size) emb crit cl trace
    haveₛ⟨bl,lb,V,lv,hv,low,cut⟩ := cb.successor_level_l Z hw (crit.limit_l Z emb) ol lx db size acc'
    have cv := ja_value_mem_l K db lc lv
    have cd : M.MemberSubset χ r := fun _ h => sub _ (ol.transitive _ cl _ h)
    exact act.amenable_l Z hw lim lx ht og ly agree lb lv bl (cut.agree_l Z hw lb lv hv db low)
      cv (ja_value_ordinals_l K crit.ordinal lc) ce xe emb crit cd cl bound hull trace
  haveₛ⟨Q,qx,part⟩ := amen.untag_l Z 1 tx
  exact ⟨Q,qx,fun y => (part y).trans (and_congr_right fun yt =>
    (read _ (ja_value_trans_l K lx _ tx _ yt)).symm)⟩

end YesMetaZFC.SetTheory.LargeCardinal
