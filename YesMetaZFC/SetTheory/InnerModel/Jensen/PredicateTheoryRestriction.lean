import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer
open scoped YesMetaZFC.Tactic.Slim

/-! # 同一参数下的纯理论截面

高表回读低表只需筛选条目的输入和全部序数实参。因而把界放到旧层高度，
仍得到旧载体上的可截取谓词。整张表本身可以不属于旧层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (e : Extensional M) in
set_predicate Rth_scope_d / rth_scope_m (ω a z) in M using e :=
  ⟪∃ x ∈ a, ∃ r ∈ z, ∃ t ∈ r, kpair0_sat_l(z,x,t) ∧
    ∃ j ∈ ω, ∃ v ∈ t, ∃ s ∈ v, kpair0_sat_l(t,j,s) ∧ ∃ l ∈ ω, fn0_sat_l(l,a,s)⟫

theoremₛ rth_scope_delta_l {n} (ω a z : Term n) : (rth_scope_m ω a z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (fn0_delta_l ..)))))))))

theoremₛ rth_scope_l (k : M.Models KP) (tag : Rd_triple_d z x j s) :
    Rth_scope_d ω a z ↔ M.mem x a ∧ M.mem j ω ∧ ∃ l, M.mem l ω ∧
      M.IsSetFunctionFromTo (kp_pair_l k) s l a := by
  haveₛ⟨t,js,xt⟩ := tag
  constructor
  · rintro ⟨_,xa,_,_,_,_,tag,_,jw,_,_,_,_,key,l,lw,fn⟩
    chaseₛ
  · rintro ⟨xa,jw,l,lw,fn⟩
    haveₛ⟨r,rz,rt⟩ := (kpair_union_l M xt t).mpr (.inr rfl)
    haveₛ⟨v,vt,sv⟩ := (kpair_union_l M js s).mpr (.inr rfl)
    exact ⟨x,xa,r,rz,t,rt,xt,j,jw,v,vt,s,sv,js,l,lw,fn0_of_function_l k fn⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω)
include hw

theoremₛ rth_row_restrict_l (sub : M.MemberSubset a b) :
    Ra_mc_row_d k ω c X a p z ↔ Ra_mc_row_d k ω c X b p z ∧ Rth_scope_d ω a z := by
  constructor
  · rintro ⟨x,t,j,s,xt,js,xa,⟨l,lw,fn⟩,h⟩
    have code := h
    haveₛ⟨_,_,_,_,_,_,iw,idx,num,_⟩ := code
    haveₛ jw := oc_pair_natural_l via [sc_num_natural_l I Z hw num]
    exact ⟨⟨x,t,j,s,xt,js,sub _ xa,⟨l,lw,fn.mono_target_l I sub⟩,h⟩,
      (rth_scope_l k ⟨t,js,xt⟩).mpr ⟨xa,jw,l,lw,fn⟩⟩
  · rintro ⟨⟨x,t,j,s,xt,js,_,_,h⟩,scope⟩
    balance via [(rth_scope_l k ⟨t,js,xt⟩).mp scope]

theoremₛ Rth_positive_d.restrict_l (sub : M.MemberSubset a b)
    (lo : Rth_positive_d k ω c X D ρ a p Q) (hi : Rth_positive_d k ω c X D ρ b p T) :
    M.mem z Q ↔ M.mem z T ∧ Rth_scope_d ω a z := by
  rw [lo z,hi z]
  constructor
  · rintro ⟨r,rs,q,qx,P,px,hit,w,tag,row⟩
    obtain ⟨yes,scope⟩ := (rth_row_restrict_l Z hw sub).mp row
    balance via []
  · rintro ⟨⟨r,rs,q,qx,P,px,hit,w,tag,row⟩,scope⟩
    exact ⟨r,rs,q,qx,P,px,hit,w,tag,(rth_row_restrict_l Z hw sub).mpr ⟨row,scope⟩⟩

theoremₛ Rth_positive_d.scope_l (tab : Rth_positive_d k ω c X D ρ a p T)
    (xt : M.mem x T) : Rth_scope_d ω a x :=
  ((tab.restrict_l Z hw (fun _ h => h) tab).mp xt).2

theoremₛ Rth_table_d.restrict_l (ot : M.IsOrdinal θ) (sub)
    (lo : Rth_table_d k ω c X θ n a p Q) (hi : Rth_table_d k ω c X θ n b p T) :
    M.mem z Q ↔ M.mem z T ∧ Rth_scope_d ω a z := by
  rcases lo with ⟨zero,f⟩ | ⟨i,in',A,ρ,su,g,t⟩ <;>
    rcases hi with ⟨empty,h⟩ | ⟨j,jn,B,σ,sv,l,u⟩
  · rw [f z,h z,rth_row_restrict_l Z hw sub]
  · exact (zero j jn).elim
  · exact (empty i in').elim
  · have eq := su.predecessor_eq Z.1 (hw.members_areOrdinals k _ g.unfold_l.1) sv
    subst j
    obtain ⟨rfl,rfl⟩ := l.unique_l Z hw ot g
    exact t.restrict_l Z hw sub u

theoremₛ Rth_table_d.scope_l (tab : Rth_table_d k ω c X θ n b p T) (zb : M.mem z T)
    (tr : M.TransitiveSet Y) (ht : Ra_height_d a Y) (ob : M.IsOrdinal b)
    (zy : M.mem z Y) : Rth_scope_d ω a z := by
  haveₛ⟨_,x,t,j,s,xt,js,xb,⟨l,lw,fn⟩,_,_,_,_,_,_,iw,idx,num,_⟩ := tab.leaf_l zb
  obtain ⟨xy,ty⟩ := xt.mem_l M tr zy
  have sy := (js.mem_l M tr ty).2
  haveₛ jw := oc_pair_natural_l via [sc_num_natural_l I Z hw num]
  refine (rth_scope_l k ⟨t,js,xt⟩).mpr ⟨(ht _).mpr ⟨xy,ob.mem xb⟩,jw,l,lw,fn.1,fn.2.1,?_⟩
  intro i il
  haveₛ⟨v,vb,iv⟩ := fn.2.2 i il
  exact ⟨v,(ht _).mpr ⟨(rd_entry_transitive_l tr sy iv).2,ob.mem vb⟩,iv⟩

/-- 升到参数域的极限时，截面性质由真初段的整表推出。 -/
theoremₛ Rth_table_d.closed_on_l (ot)
    (lim : M.IsLimitOrdinal β) (lu : Ja_value_d B β U) (ht : Ra_height_d ν U)
    (on : M.IsOrdinal ν) (tab : Rth_table_d k ω c X θ n ν p T)
    (earlier : ∀ a, M.mem a ν → ∃ Q, M.mem Q U ∧ Rth_table_d k ω c X θ n a p Q) :
    Ra_closed_d T U := by
  have cl := (ja_value_closed_l K lim.1 lu).1
  refine ⟨cl,?_⟩
  intro E eu W cut
  haveₛ⟨b,Y,bn,_,⟨_,_,ly,height⟩,ey,_⟩ := ja_layer_pair_l via []
  haveₛ⟨Q,qu,low⟩ := earlier b bn
  have ty := ja_value_trans_l K ly
  apply (cl.with_pred_l k qu).2 E eu W
  refine ra_cut_iff_l.mpr fun z => (ra_cut_iff_l.mp cut z).trans (and_congr_right fun ze => ?_)
  exact ⟨fun zt => (low.restrict_l Z hw ot (on.transitive _ bn) tab).mpr
    ⟨zt,tab.scope_l Z hw zt ty height on (ty E ey z ze)⟩,
    fun zq => ((low.restrict_l Z hw ot (on.transitive _ bn) tab).mp zq).1⟩

/-- 取界恰好为旧高度的整张表。它的每个截面由某一张真低表给出。 -/
theoremₛ Rth_level_d.master_l (ot) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d B ν U) (ht)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (ux : M.MemberSubset U X) (old : ∀ W, M.mem W X → M.MemberSubset W κ → M.mem W U)
    (lev : Rth_level_d k ω c X θ n D ρ) (nr : M.MemberSubset ν ρ) (px : M.mem p X) :
    ∃ T, Rth_table_d k ω c X θ n ν p T ∧ M.MemberSubset T U ∧ Ra_closed_d T U := by
  haveₛ⟨T,tab⟩ := lev.table_l Z hw ν p
  have cl := (ja_value_closed_l K lim.1 lu).1
  have sub : M.MemberSubset ν U := fun i h => ((ht i).mp h).1
  refine ⟨T,tab,tab.bounded_l Z hw cl (ja_nat_subset_l Z hw lu (sub κ kn)) sub,?_⟩
  exact tab.closed_on_l Z hw ot lim lu ht lim.1 (fun a an =>
    lev.low_table_l Z hw lim lu ht kn num ux old oa lx ot an (nr _ an) px)

end YesMetaZFC.SetTheory.InnerModel
