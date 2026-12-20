import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRoot
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveDegree
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalOperations
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredAdjunction

/-! # 从迭代根选取遗漏的见证参数

测试程序和定义域都在根图的值域里。有界反射使成功参数也能取在值域里。
因此所有保持根常数的移位都固定这份见证，不必为它另留一段临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V a W Y b R S f n P F x p v D q s : M.Domain}

/-- 将测试域 D 与见证参数 p 配成一对。 -/
structure Dj_mark_m (ω η B W P n s q : M.Domain) where
  v : M.Domain
  D : M.Domain
  p : M.Domain
  F : M.Domain
  x : M.Domain
  small : M.mem s η
  ordinal : M.IsOrdinal s
  naturals : M.mem ω s
  low : M.mem v s
  bound : Ra_bounded_d v D
  member : M.mem q W
  pair : KPair_d M q D p
  program : Rd_entry_d n F P
  missing : ¬ M.mem x B
  read : ∀ i, M.mem i x ↔ M.mem i D ∧ Ra_pos_d W F p i

variable (e : Extensional M) in
private set_predicate Dj_has_test_d / dj_has_test_m (W F D x) in M using e :=
  ⟪∃ p ∈ W, ∀ i ∈ D, i ∈ x ↔ Ra_pos_d(W,F,p,i)⟫

private theoremₛ dj_has_test_delta_l {m} (W F D x : Term m) : (dj_has_test_m W F D x).IsDelta0 :=
  .existsMem _ (.forallMem _ (.iff (.mem ..) (ra_pos_delta_l ..)))

variable (e : Extensional M) in
private set_predicate Dj_test_at_d / dj_test_at_m (W F D x p) in M using e :=
  ⟪∀ i ∈ D, i ∈ x ↔ Ra_pos_d(W,F,p,i)⟫

private theoremₛ dj_test_at_delta_l {m} (W F D x p : Term m) : (dj_test_at_m W F D x p).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (ra_pos_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω θ V W Y P)
include t

theoremₛ Ra_mclosed_d.unpair_l {A y} (nw : M.mem n ω)
    (cl : Ra_mclosed_d W P n A) (pa : M.mem p A) (pair : KPair_d M p x y) : M.mem x A ∧ M.mem y A := by
  obtain_dep ⟨_,nl,left⟩ := t.coord_l Z nw true
  obtain_dep ⟨_,nr,right⟩ := t.coord_l Z nw false
  exact ⟨cl.2.2 _ nl _ pa _ (left.value_l (cl.1 _ pa) pair),
    cl.2.2 _ nr _ pa _ (right.value_l (cl.1 _ pa) pair)⟩

theoremₛ Dj_active_degree_d.root_l (leg : Dj_leg_d k d X U θ T V f)
    (ux : M.MemberSubset U X) (lim : M.IsLimitOrdinal η) (ed : M.MemberSubset η d) (we : M.mem ω η)
    (src : Dj_active_gap_d η B d X U b R S) (dst : Dj_active_gap_d η B θ T V a W Y)
    (deg : Dj_active_degree_d ω η B W P n) :
    ∃ s q, (∃ r, Rd_entry_d r q f) ∧ Nonempty (Dj_mark_m ω η B W P n s q) := by
  obtain_dep ⟨v,D,F,p,x,ve,dw,bd,nf,pw,xy,_,out,read⟩ := deg.witness_l Z t dst.old
  obtain ⟨m,_,_,_⟩ := leg.base_l Z ux
  obtain ⟨_,rw⟩ := leg.gap_l Z ux ed src dst
  obtain_dep ⟨_,oi,lx⟩ := m.level
  obtain_dep ⟨_,_,_,_,sx,sy,g⟩ := m.graph
  have fin := g.fin_map_l k sx sy (ja_value_trans_l K lx) m.trans
  obtainₛ A,ran := ⟪ranₛ(f)⟫ via g.inject.1
  have cl := fin.closed_image_l Z (ja_value_closed_l K oi lx) ran
  have ta := (ran θ).mpr ⟨d,m.move⟩
  have fa := t.local_l Z cl ((ran W).mpr ⟨R,rw⟩) ta nf
  obtain_dep ⟨G,gf⟩ := (ran F).mp fa
  have fix {z} (zt : M.mem z T) (low : Ra_bounded_d v z) :=
    let h := leg.bounded_l Z (ed _ ve) low
    h.2 (h.1.mpr zt)
  have dd := fix (m.trans W (g.inject.1.output_mem_of_pairMember rw) D dw) bd
  have xx := fix (dst.inside _ xy) (bd.imp (fun sub i ix => sub _ ((read i).mp ix).1)
    (fun sub i ix => sub _ ((read i).mp ix).1))
  have push : Dj_has_test_d R G D x ↔ Dj_has_test_d W F D x := by
    transferₛ via (m.delta_l Z) using [rw,gf,dd,xx,dj_has_test_delta_l]
  obtain_dep ⟨u,ur,test⟩ := push.mpr ⟨p,pw,fun i id' => (read i).trans (and_iff_right id')⟩
  obtain_dep ⟨p',_,up⟩ := g.inject.1.2.2 u
    (ja_value_trans_l K lx R (g.inject.1.input_mem_of_pairMember rw) u ur)
  have use : Dj_test_at_d R G D x u := test
  have hit : Dj_test_at_d W F D x p' := by
    transferₛ from use via (m.delta_l Z) using [rw,gf,dd,xx,up,dj_test_at_delta_l]
  have same i : M.mem i x ↔ M.mem i D ∧ Ra_pos_d W F p' i :=
    (and_iff_right_of_imp (fun ix => ((read i).mp ix).1)).symm.trans (and_congr_right (hit i))
  have both : ∃ s, M.mem s η ∧ M.mem ω s ∧ M.mem v s := by
    rcases lim.1.compare_eq_l Z.1 we ve with rfl | lt | gt
    · obtain_dep ⟨s,_,hs⟩ := KP.ordinal_successor_l k (lim.1.mem we)
      exact ⟨s,oc_succ_in_lim_l k lim we hs,hs.predecessor_mem,hs.predecessor_mem⟩
    · obtain_dep ⟨s,_,hs⟩ := KP.ordinal_successor_l k (lim.1.mem ve)
      exact ⟨s,oc_succ_in_lim_l k lim ve hs,(hs _).mpr (.inl lt),hs.predecessor_mem⟩
    · obtain_dep ⟨s,_,hs⟩ := KP.ordinal_successor_l k (lim.1.mem we)
      exact ⟨s,oc_succ_in_lim_l k lim we hs,hs.predecessor_mem,(hs _).mpr (.inl gt)⟩
  obtain_dep ⟨s,se,ws,vs⟩ := both
  obtain_dep ⟨q,qa,tag⟩ := cl.1.pair_l k ((ran _).mpr ⟨_,dd⟩) ((ran _).mpr ⟨_,up⟩)
  have qw := (t.base_l Z).closed .opair D p' D dw ((fin.member up rw).mp ur) dw q (rd_opair_value_l Z.1 tag)
  exact ⟨s,q,(ran _).mp qa,⟨v,D,p',F,x,se,lim.1.mem se,ws,vs,bd,qw,tag,nf,out,same⟩⟩

end YesMetaZFC.SetTheory.InnerModel
