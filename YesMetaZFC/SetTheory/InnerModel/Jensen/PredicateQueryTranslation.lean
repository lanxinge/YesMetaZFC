import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQueryNumber

/-! # 低层中可核验的理论条目变换

每个合法条目可改用低序数串询问同一个问题。变换只记录两个实际查询的编号、
程序前后缀和输入串。量词的界不含高层默认参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable {j' a' : M.Domain}

variable (k : M.Models KP) in
set_predicate Sbc_change_d / sbc_change_m (U ω C b V d i j j') in M using k,k.1 :=
  ⟪∃ a ∈ U, ∃ m ∈ ω, ∃ F ∈ U, ∃ r ∈ m,
    ∃ a' ∈ U, ∃ n ∈ ω, ∃ G ∈ U, ∃ r' ∈ n,
      Sbc_index_d(U,j,i,a,m,F,r) ∧ Sbc_index_d(U,j',i,a',n,G,r') ∧
      Sbc_translation_d(U,ω,C,b,V,d,m,F,r,n,G,r')⟫

variable (k : M.Models KP) in
set_predicate Sbc_move_d / sbc_move_m (U ω C α κ f e z z') in M using k,k.1 :=
  ⟪∃ x ∈ α, ∃ j ∈ ω, ∃ s ∈ U, ∃ l ∈ ω, ∃ j' ∈ ω, ∃ t ∈ U,
    ∃ b ∈ ω, ∃ V ∈ U, ∃ d ∈ ω, ∃ i ∈ b,
      rd_triple0_sat_l(z,x,j,s) ∧ rd_triple0_sat_l(z',e,j',t) ∧ fn0_sat_l(l,α,s) ∧
      Sbc_slots_d(b,d,V) ∧ Sbc_word_d(α,κ,f,e,l,s,i,x,b,V,d,t) ∧
      Sbc_change_d(U,ω,C,b,V,d,i,j,j')⟫

theoremₛ sbc_change_delta_l {n} (U ω C b V d i j j' : Term n) :
    (sbc_change_m U ω C b V d i j j').IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (sbc_index_delta_l ..) (.conj (sbc_index_delta_l ..) (sbc_translation_delta_l ..))

theoremₛ sbc_move_delta_l {n} (U ω C α κ f e z z' : Term n) :
    (sbc_move_m U ω C α κ f e z z').IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_triple0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (sbc_slots_delta_l ..) (.conj (sbc_word_delta_l ..) (sbc_change_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} {o : Bool} {z' : M.Domain}
variable (hw : M.IsOmega ω) (wu : M.MemberSubset ω U) (sheet : Sbc_sheet_d k U C φ)
    (fn : M.IsSetInjectionFromTo I f β κ) (mark : Rd_entry_d α e f)
include hw wu sheet fn mark

theoremₛ Sbc_move_d.read_l (tu : M.TransitiveSet U)
    (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (spec : Sbc_reader_d φ X A o) (ax : M.MemberSubset α X) (kx : M.MemberSubset κ X)
    (move : Sbc_move_d k U ω C α κ f e z z')
    (ux : M.mem u X) (vx : M.mem v X) (param : Sbc_param_d o u v f e) :
    Ra_mc_row_d k ω c X α u z ↔ Ra_mc_row_d k ω c X κ v z' := by
  obtain_dep ⟨x,xa,j,_,s,_,l,lw,j',_,t,_,b,_,V,_,d,dw,i,ib,tag,key,ss,slots,word,
    a,_,m,_,F,fu,r,_,a',_,n,_,G,gu,r',_,old,new,trans⟩ := move
  have sn := fn0_function_l k ss
  have ek := fn.1.output_mem_of_pairMember mark
  have left := (old.read_l Z hw tu fu).1.1
  have right := (new.read_l Z hw tu gu).1.1
  rw [old.row_l Z hw tu fu tag xa lw sn,new.row_l Z hw tu gu key ek dw (fn0_function_l k word.1)]
  exact trans.witness_l Z hw tr hs tu wu sheet spec ax kx fn mark xa left right fu gu dw slots ib lw sn word ux vx param

/-- 原条目只需合法。给定一个正答案即可从中读出全部语法条件。 -/
theoremₛ sbc_move_l (oa : M.IsOrdinal η) (lu : Ja_value_d B η U)
    (au : M.MemberSubset α U) (ku : M.MemberSubset κ U) (ab : M.SuccessorOf β α)
    (hit : Ra_mc_row_d k ω c X α p z) :
    ∃ z', M.mem z' U ∧ Sbc_move_d k U ω C α κ f e z z' := by
  have tu := ja_value_trans_l K lu
  have cl := (ja_value_closed_l K oa lu).1
  obtain_dep ⟨x,w,j,s,xw,js,xa,⟨l,lw,sn⟩,v,i,a,m,F,r,iw,idx,num,ha,_⟩ := hit
  have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
  have su := rd_finite_seq_mem_l Z hw cl (au x xa) lw (sn.mono_target_l I au)
  have aU := rd_sformula_mem_l Z hw cl wu ha.1
  have fu := (ha.1.1.mem_l M tu aU).1
  have old := sbc_index_l Z hw oa lu wu ha iw num idx
  obtain_dep ⟨b,bw,bound,ib,_⟩ := sbound_above_l I Z hw ha.1.2.1 iw iw
  obtain_dep ⟨d,V,dw,slots⟩ := sbc_slots_l Z hw bw
  have vu := rd_finite_seq_mem_l Z hw cl fu bw
    ((fn0_function_l k slots.2.1.1).mono_target_l I (tu d (wu d dw)))
  obtain_dep ⟨a',n,G,r',ha',trans⟩ := sbc_translation_l Z hw tu wu sheet dw slots cl bw ha bound
  have aU' := rd_sformula_mem_l Z hw cl wu ha'.1
  have gu := (ha'.1.1.mem_l M tu aU').1
  obtain_dep ⟨v',num'⟩ := sc_num_exists_l I Z hw ha'.1
  have vw := sc_num_natural_l I Z hw num'
  obtain_dep ⟨j',idx'⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k _ vw) (hw.members_areOrdinals k _ iw)
  have jw' := oc_pair_natural_l I Z hw vw iw idx'
  have new := sbc_index_l Z hw oa lu wu ha' iw num' idx'
  obtain_dep ⟨t,word⟩ := sbc_word_l Z ab fn.1 mark sn xa slots i
  have tx := rd_finite_seq_mem_l Z hw cl fu dw ((fn0_function_l k word.1).mono_target_l I ku)
  obtain_dep ⟨z',key⟩ := pc_triple_exists_l k e j' t
  have zu := cl .triple e j' t (ku e (fn.1.output_mem_of_pairMember mark)) (wu j' jw') tx z' (rd_triple_value_l Z.1 key)
  exact ⟨z',zu,x,xa,j,jw,s,su,l,lw,j',jw',t,tx,b,bw,V,vu,d,dw,i,ib,⟨w,js,xw⟩,key,fn0_of_function_l k sn,
    slots,word,a,aU,m,ha.1.2.1.1,F,fu,r,ha.1.2.2,a',aU',n,ha'.1.2.1.1,G,gu,r',ha'.1.2.2,old,new,trans⟩

end YesMetaZFC.SetTheory.InnerModel
