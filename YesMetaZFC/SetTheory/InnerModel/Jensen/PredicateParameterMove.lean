import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterTranslation

/-! # 低序数插入时查询条目的有界变换
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R j d i x a b r δ A n z t F p u v w α : M.Domain}
variable {η m v' B J s U W G a' K C z' r' l : M.Domain}

variable (k : M.Models KP) in
/-- U 只装语法与编译证书。W 单独容纳序数实参列，
因此实参界不必属于一个更早的构造层。 -/
set_predicate Rp_move_d / rp_move_m (U W ω C α δ z z') in M using k,k.1 :=
  ⟪∃ x ∈ α, ∃ j ∈ ω, ∃ s ∈ W, ∃ l ∈ ω, ∃ j' ∈ ω, ∃ t ∈ W,
    ∃ b ∈ ω, ∃ J ∈ U, ∃ e ∈ ω, ∃ d ∈ ω, ∃ i ∈ b,
      rd_triple0_sat_l(z,x,j,s) ∧ rd_triple0_sat_l(z',δ,j',t) ∧ fn0_sat_l(l,α,s) ∧
      Sbc_slots_d(b,e,J) ∧ Rp_word_d(α,l,s,i,x,b,J,e,d,t) ∧
      Sbc_change_d(U,ω,C,b,J,e,i,e,j,j')⟫

theoremₛ rp_move_delta_l {n} (U W ω C α δ z z' : Term n) :
    (rp_move_m U W ω C α δ z z').IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_triple0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (sbc_slots_delta_l ..) (.conj (rp_word_delta_l ..) (sbc_change_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {φ : Sb_src 3} {Δ : M.Domain → M.Domain → M.Domain → Prop}
variable (hw : M.IsOmega ω) (wu : M.MemberSubset ω U) (sheet : Sbc_sheet_d k U C φ)
include hw wu sheet

theoremₛ Rp_move_d.read_l (tu : M.TransitiveSet U)
    (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (spec : Sbc_reader_d φ X A Δ)
    (ax : M.MemberSubset α X) (da : M.mem δ α)
    (move : Rp_move_d k U W ω C α δ z z')
    (ux : M.mem u X) (vx : M.mem v X) (step : Rp_shift_d Δ α δ u v) :
    Ra_mc_row_d k ω c X α u z ↔ Ra_mc_row_d k ω c X α v z' := by
  haveₛ⟨x,xa,j,_,s,_,l,lw,j',_,t,_,b,_,J,_,e,ew,d,dw,i,ib,tag,key,ss,slots,word,
    a,_,m,_,F,fu,r,_,a',_,n,_,G,gu,r',_,old,new,trans⟩ := move
  have sn := fn0_function_l k ss
  have left := (old.read_l Z hw tu fu).1.1
  have right := (new.read_l Z hw tu gu).1.1
  rw [old.row_l Z hw tu fu tag xa lw sn,new.row_l Z hw tu gu key da dw (fn0_function_l k word.1)]
  exact word.witness_l Z hw tr hs tu wu sheet spec ax xa da left right fu gu ew slots ib trans
    lw sn dw ux vx step

theoremₛ rp_move_l (oa : M.IsOrdinal η) (lu : Ja_value_d B η U)
    (cover : ∀ m s, M.mem m ω → M.IsSetFunctionFromTo I s m α → M.mem s W)
    (δ : M.Domain) (hit : Ra_mc_row_d k ω c X α p z) :
    ∃ z', Rp_move_d k U W ω C α δ z z' := by
  have tu := ja_value_trans_l K lu
  have cl := (ja_value_closed_l K oa lu).1
  haveₛ⟨x,w,j,s,xw,js,xa,⟨l,lw,sn⟩,v,i,a,m,F,r,iw,idx,num,ha,_⟩ := hit
  haveₛ jw := oc_pair_natural_l via [sc_num_natural_l I Z hw num]
  haveₛ aU := rd_sformula_mem_l via [ha.1]
  have fu := (ha.1.1.mem_l M tu aU).1
  haveₛ old := sbc_index_l via []
  haveₛ⟨b,bw,bound,ib,_⟩ := sbound_above_l I Z hw ha.1.2.1 iw iw
  haveₛ⟨d,e,J,dw,ew,slots,cut⟩ := rp_slots_l Z hw bw l i
  haveₛ ju := rd_finite_seq_mem_l via [(fn0_function_l k slots.2.1.1).mono_target_l I (tu e (wu e ew))]
  haveₛ⟨a',n,G,r',ha',trans⟩ := sbc_translation_l via []
  haveₛ aU' := rd_sformula_mem_l via [ha'.1]
  have gu := (ha'.1.1.mem_l M tu aU').1
  haveₛ⟨v',num'⟩ := sc_num_exists_l I Z hw ha'.1
  have vw := sc_num_natural_l I Z hw num'
  haveₛ⟨j',idx'⟩ := oc_pair_exists_l I Z (hw.members_areOrdinals k _ vw) (hw.members_areOrdinals k _ ew)
  haveₛ jw' := oc_pair_natural_l via []
  haveₛ new := sbc_index_l via [ha']
  haveₛ⟨t,word⟩ := rp_word_l Z sn xa slots cut
  haveₛ⟨z',key⟩ := pc_triple_exists_l k δ j' t
  exact ⟨z',x,xa,j,jw,s,cover _ _ lw sn,l,lw,j',jw',t,cover _ _ dw (fn0_function_l k word.1),
    b,bw,J,ju,e,ew,d,dw,i,ib,⟨w,js,xw⟩,key,fn0_of_function_l k sn,slots,word,
    a,aU,m,ha.1.2.1.1,F,fu,r,ha.1.2.2,a',aU',n,ha'.1.2.1.1,G,gu,r',ha'.1.2.2,old,new,trans⟩

end YesMetaZFC.SetTheory.InnerModel
