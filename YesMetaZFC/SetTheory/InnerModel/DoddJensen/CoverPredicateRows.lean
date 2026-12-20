import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateTransport

/-! # 下降反证的有界读法

把链、原图的限制及代表域作为集合参数交给第二个壳。比较所需的低表
分别在 L 和 N 里找，不要求下降链的目标坐标被中间箭头逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η L X N r D E w O : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
/-- 每个代表只在 v 上取值，目标坐标在 r(v) 中。 -/
set_predicate Dj_rep0_d / dj_rep0_m (η X N r p) in M using e :=
  ⟪∃ f ∈ X, ∃ v ∈ η, ∃ δ ∈ N, ∃ s ∈ δ, kpair0_sat_l(p,f,s) ∧
    rd_entry0_sat_l(v,δ,r) ∧ Fn0_d(v,X,f)⟫

theoremₛ dj_rep0_delta_l {n} (η X N r p : Term n) : (dj_rep0_m η X N r p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (fn0_delta_l ..))))))

set_predicate Dj_test0_d / dj_test0_m (X L N r p q) in M :=
  ⟪∃ f ∈ X, ∃ g ∈ X, ∃ s ∈ N, ∃ t ∈ N, ∃ H ∈ L, ∃ K ∈ N,
    kpair0_sat_l(p,f,s) ∧ kpair0_sat_l(q,g,t) ∧ rd_entry0_sat_l(H,K,r) ∧ rd_entry0_sat_l(s,t,K) ∧
    ∀ i ∈ L, ∀ j ∈ L, rd_entry0_sat_l(i,j,H) →
      ∃ x ∈ X, ∃ y ∈ X, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,g) ∧ x ∈ y⟫

theoremₛ dj_test0_delta_l {n} (X L N r p q : Term n) : (dj_test0_m X L N r p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (.mem ..)))))))))))))))))

variable (e : Extensional M) in
set_predicate Dj_gap_rows_d / dj_gap_rows_m (ω η L X N r D w) in M using e :=
  ⟪Fn0_d(L,N,r) ∧ Fn0_d(ω,D,w) ∧ (∀ p ∈ D, Dj_rep0_d(η,X,N,r,p)) ∧
    ∀ i ∈ ω, ∀ j ∈ ω, ∀ p ∈ D, ∀ q ∈ D, KP.succ0_sat_l(j,i) →
      rd_entry0_sat_l(i,p,w) → rd_entry0_sat_l(j,q,w) → Dj_test0_d(X,L,N,r,q,p)⟫

theoremₛ dj_gap_rows_delta_l {n} (ω η L X N r D w : Term n) :
    (dj_gap_rows_m ω η L X N r D w).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (.forallMem _ (dj_rep0_delta_l ..))
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (dj_test0_delta_l ..))))))))))

/-- 顶层每份实际反证都给出同一条链上的有界证书。 -/
theoremₛ Dj_gap_bad_d.rows_l (l : M.Models KP) (tn : M.TransitiveSet N)
    (map : M.IsSetFunctionFromTo (kp_pair_l l) r L N)
    (bad : Dj_gap_bad_d ω η X r w O) : ∃ D, Dj_gap_rows_d ω η L X N r D w := by
  obtain_dep ⟨D,E,raw,fn,desc,_⟩ := dj_gap_bad_iff_l.mp bad
  refine ⟨D,fn0_of_function_l l map,fn,?_,?_⟩
  · intro p pd
    obtain_dep ⟨x,px⟩ := (raw.domain p).mp pd
    exact ⟨x.fn,x.member,x.dom,x.low,x.image,map.output_mem_of_pairMember x.move,x.pt,x.index,px,x.move,x.graph⟩
  · intro i _ j _ p pd q qd ij ip jq
    obtain_dep ⟨x,px⟩ := (raw.domain p).mp pd
    obtain_dep ⟨y,qy⟩ := (raw.domain q).mp qd
    obtain_dep ⟨H,K,hk,hit,yes⟩ := (raw.test_l qy px).mp (desc i j p q ij ip jq)
    have inside (z : Dj_gap_term_m η X X r) := tn z.image (map.output_mem_of_pairMember z.move) z.pt z.index
    refine ⟨y.fn,y.member,x.fn,x.member,y.pt,inside y,x.pt,inside x,H,map.input_mem_of_pairMember hk,
      K,map.output_mem_of_pairMember hk,qy,px,hk,hit,?_⟩
    intro a _ b _ ab
    obtain_dep ⟨v,u,av,bu,vu⟩ := yes ab
    exact ⟨v,(y.graph.bound_l av).2,u,(x.graph.bound_l bu).2,av,bu,vu⟩

/-- 只改坐标，函数保持为压回后的函数。同一张 σ 同时搬运比较表和坐标。 -/
private set_predicate Dj_swap_point_d / dj_swap_point_m (σ p q) in M :=
  ⟪∃ f s t, kpair0_sat_l(p,f,s) ∧ rd_entry0_sat_l(s,t,σ) ∧ kpair0_sat_l(q,f,t)⟫

variable {A B σ j U V : M.Domain} (src : Ra_delta_map_d k A B σ)
  (next : ∀ ⦃H K⦄, Rd_entry_d H K r → ∃ W, Rd_entry_d K W σ ∧ Rd_entry_d H W j)
include src next

private theoremₛ dj_test0_swap_l {p q b d} (tl : M.TransitiveSet L) (test : Dj_test0_d X L N r p q)
    (pb : Dj_swap_point_d σ p b) (qd : Dj_swap_point_d σ q d) : Dj_gap_edge_d j b d := by
  obtain_dep ⟨f,_,g,_,s,_,t,_,H,hl,K,_,ps,qt,hk,st,check⟩ := test
  obtain_dep ⟨_,_,u,tag,su,bu⟩ := pb
  obtain_dep ⟨_,_,v,tag',tv,dv⟩ := qd
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt tag'
  obtain_dep ⟨W,kw,hw⟩ := next hk
  have uv : Rd_entry_d u v W := by transferₛ from st via src.delta using [su,tv,kw] reading rd_entry0_sat_l
  refine ⟨f,u,g,v,H,W,bu,dv,hw,uv,?_⟩
  intro i l il
  have ⟨hi,hl'⟩ := rd_entry_transitive_l tl hl il
  balance via [check i hi l hl' il]

/-- 在压回的行上，坐标再经 σ 恰好返回原来的目标值。
对所有这些代表的集合取极小元，后继行给出更小的成员。 -/
theoremₛ Dj_gap_rows_d.descend_l (hw : M.IsOmega ω) (ta : M.TransitiveSet A)
    (tl : M.TransitiveSet L) (rows : Dj_gap_rows_d ω η L X N r D w)
    (raw : Dj_gap_raw_d η X X j U V) : ¬ Wf_rel_d U V := by
  intro wf
  obtainₛ S,cut := ⟪b ∈ U | ∃ i ∈ ω, ∃ p ∈ D, rd_entry0_sat_l(i,p,w) ∧ Dj_swap_point_d(σ,p,b)⟫
  have line i (iw : M.mem i ω) :
      ∃ p b, M.mem p D ∧ Rd_entry_d i p w ∧ Dj_swap_point_d σ p b ∧ M.mem b S := by
    obtain_dep ⟨p,pd,ip⟩ := rows.2.1.2.1 i iw
    obtain_dep ⟨f,fx,v,ve,δ,_,s,sd,tag,mv,fn⟩ := rows.2.2.1 p pd
    obtain_dep ⟨γ,dg,vg⟩ := next mv
    obtain_dep ⟨t,_,st⟩ := src.inject.1.2.2 s (ta δ (src.inject.1.input_mem_of_pairMember dg) s sd)
    have tg : M.mem t γ := by transferₛ from sd via src.delta using [st,dg] reading Formula.satisfies_mem_iff
    obtain_dep ⟨b,bt⟩ := I.total f t
    have bu := (raw.domain b).mpr ⟨⟨v,γ,f,t,ve,vg,tg,fx,fn⟩,bt⟩
    have pb : Dj_swap_point_d σ p b := ⟨f,s,t,tag,st,bt⟩
    exact ⟨p,b,pd,ip,pb,(cut b).mpr ⟨bu,i,iw,p,pd,ip,pb⟩⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨_,b,_,_,_,bs⟩ := line o ow
  obtain_dep ⟨x,xs,min⟩ := wf S (fun y h => ((cut y).mp h).1) ⟨b,bs⟩
  obtain_dep ⟨xu,i,iw,p,pd,ip,px⟩ := (cut x).mp xs
  obtain_dep ⟨l,il,lw⟩ := hw.1.2 i iw
  obtain_dep ⟨q,y,qd,lq,qy,ys⟩ := line l lw
  have cmp := rows.2.2.2 i iw l lw p pd q qd il ip lq
  exact min y ys ((raw.edge (p := y) (q := x)).mpr
    ⟨((cut y).mp ys).1,xu,dj_test0_swap_l Z src next tl cmp qy px⟩)

omit src next in
/-- 压回第二个壳的反证在早期限制图上仍是反证。源函数及目标表分别沿同一张图
搬运，最后比较的是原目标坐标。 -/
theoremₛ Dj_gap_rows_d.pull_l {B' B₀ B₁ T σ p j₀ θ L₀ X₀ N₀ r₀ D₀ w₀ : M.Domain}
    {Φ : List Lr_formula} (hw : M.IsOmega ω) (m : Lr_map_d k ω A σ Φ)
    (top : M.IsSetFunctionFromTo I p B' T) (early : M.IsSetFunctionFromTo I j₀ B₀ B₁)
    (res : M.IsRestrictionOf I r p L) (cut : M.IsRestrictionOf I j j₀ L₀)
    (commute : ∀ ⦃x z⦄, Rd_entry_d x z j₀ → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p)
    (lb : M.MemberSubset L₀ B₀) (tl : M.TransitiveSet L₀)
    (et : Rd_entry_d θ η σ) (ll : Rd_entry_d L₀ L σ)
    (xx : Rd_entry_d X₀ X σ) (nn : Rd_entry_d N₀ N σ) (rr : Rd_entry_d r₀ r σ)
    (dd : Rd_entry_d D₀ D σ) (ww : Rd_entry_d w₀ w σ)
    (rows : Dj_gap_rows_d ω η L X N r D w) (raw : Dj_gap_raw_d θ X₀ X₀ j U V) : ¬ Wf_rel_d U V := by
  obtain_dep ⟨_,_,_,Z',_,_,_,_,map,_⟩ := m.graph
  have lift : Ra_delta_map_d k A Z' σ := ⟨map.1,fun {_ φ} d c => m.delta_l Z hw φ c d⟩
  have pull : Dj_gap_rows_d ω θ L₀ X₀ N₀ r₀ D₀ w₀ := by
    transferₛ from rows via lift.delta using [m.omega_l Z hw,et,ll,xx,nn,rr,dd,ww,dj_gap_rows_delta_l]
  refine pull.descend_l Z lift ?_ hw m.trans tl raw
  intro H K hk
  have ⟨hl,kn⟩ := pull.1.bound_l hk
  obtain_dep ⟨W,_,hw'⟩ := early.2.2 H (lb _ hl)
  obtain_dep ⟨Q,hq,qw⟩ := commute hw'
  obtain_dep ⟨S,ks⟩ := m.value_l (m.trans N₀ (m.src_l nn) _ kn)
  have qs := (res.2 Q S).mp ((m.entry_l Z hw hq ks rr).mp hk)
  exact ⟨W,top.1.2 Q S W qs.2 qw ▸ ks,(cut.2 H W).mpr ⟨hl,hw'⟩⟩

end YesMetaZFC.SetTheory.InnerModel
