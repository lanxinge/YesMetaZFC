import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateQuotient
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseLow

/-! # 把全壳上的比较还原到迭代层共有的低表

比较族可使用 B 的全部表。只要代表的图属于某个更大的 Jensen 层 Y，
每一对代表的精确隶属矩阵就在 Y 中。将 B 的表与低矩形相交，得到同一张矩阵。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η B a X N j Ξ Y L r D E A C : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Rep" => Dj_gap_term_m η X Ξ j

private set_predicate Dj_table_pair_d / dj_table_pair_m (p v T f g) bound in M :=
  ⟪∃ i ∈ v, ∃ l ∈ v, kpair0_sat_l(p,i,l) ∧ ∃ x ∈ T, ∃ y ∈ T,
    rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(l,y,g) ∧ x ∈ y⟫

private theoremₛ dj_table_pair_delta_l : dj_table_pair_m.IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))))

variable (m : Dj_family_d k R η B a X N j Ξ) (host : Ra_level_d A Y)
  (xy : M.MemberSubset X Y) (sub : M.MemberSubset Ξ Y) (dom : Dj_table_domain_d η B Y L)
  (cut : M.IsRestrictionOf I r j L)
include m host xy sub dom cut

private theoremₛ Dj_family_d.restrict_test_l {x y : Rep} (hit : x.test y M.mem) :
    ∃ H P, Rd_entry_d H P r ∧ Rd_entry_d x.pt y.pt P ∧
      ∀ i l, Rd_entry_d i l H → Dj_apply_d x.fn y.fn M.mem i l := by
  obtain_dep ⟨b,ob,lev⟩ := host
  obtain_dep ⟨v,ve,lv,xv,yv⟩ := m.two_l Z x.low y.low
  obtain_dep ⟨_,_,w⟩ := m.window ve lv
  obtain_dep ⟨S,_,sb,_,exactS,_⟩ := m.compare_l Z x y (.inr rfl)
  have vb := m.low _ ve
  have vy := xy v (m.inside _ ve)
  obtain_dep ⟨Q,qb,sq⟩ := ja_prod_l k m.closed vb vb
  have qy := (ja_value_closed_l K ob lev).1 .prod v v v vy vy vy Q (fun p => by
    rw [sq p]
    exact ⟨fun ⟨i,iv,l,ll,tag⟩ => ⟨i,l,iv,ll,tag⟩,fun ⟨i,l,iv,ll,tag⟩ => ⟨i,iv,l,ll,tag⟩⟩)
  obtainₛ H,sep := ⟪p ∈ S | p ∈ Q⟫
  have hb := (m.closed.with_pred_l k qb).2 S sb H (ra_cut_iff_l.mpr sep)
  have read i l : Rd_entry_d i l H ↔ Dj_apply_d x.fn y.fn M.mem i l := by
    refine ⟨fun ⟨p,tag,ph⟩ => (exactS i l).mp ⟨p,tag,((sep p).mp ph).1⟩,?_⟩
    intro ok
    obtain_dep ⟨p,tag,ps⟩ := (exactS i l).mpr ok
    obtain_dep ⟨u,t,iu,lt,_⟩ := ok
    exact ⟨p,tag,(sep p).mpr ⟨ps,(sq p).mpr ⟨i,lv.1.transitive _ xv _ (x.graph.bound_l iu).1,
      l,lv.1.transitive _ yv _ (y.graph.bound_l lt).1,tag⟩⟩⟩
  have fx := sub _ x.member
  have gy := sub _ y.member
  let f : Fin 2 → M.Domain := Fin.cases x.fn (fun _ => y.fn)
  obtain_dep ⟨T,ty,_,_,_,values⟩ := dj_coord_enclosure_l Z ob lev vy f (Fin.cases fx (fun _ => gy))
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ dj_table_pair_m
    delta0 := deltaₛ dj_table_pair_delta_l }
  let ρ : Env M 4 := ⟨Fin.cases v (Fin.cases T (Fin.cases x.fn (fun _ => y.fn))),fun _ => T⟩
  have sat p : φ.denote ρ p ↔ Dj_table_pair_d p v T x.fn y.fn := readₛ dj_table_pair_sat_l Z.1 _
  obtain_dep ⟨W,wy,form⟩ := ja_separation_l Z ob lev qy φ ρ (Fin.cases vy (Fin.cases ty (Fin.cases fx (fun _ => gy))))
  have eq : H = W := by
    apply Z.1.eq_of_same_members
    intro p
    rw [form p,sat p]
    constructor
    · intro ph
      have pq := ((sep p).mp ph).2
      obtain_dep ⟨i,iv,l,ll,tag⟩ := (sq p).mp pq
      obtain_dep ⟨u,t,iu,lt,ut⟩ := (read i l).mp ⟨p,tag,ph⟩
      exact ⟨pq,i,iv,l,ll,tag,u,values i u 0 iu,t,values l t 1 lt,iu,lt,ut⟩
    · rintro ⟨pq,i,_,l,_,tag,u,_,t,_,iu,lt,ut⟩
      obtain_dep ⟨q,tag',qh⟩ := (read i l).mpr ⟨u,t,iu,lt,ut⟩
      exact I.unique tag' tag ▸ qh
  have hl := (dom.read_l H).mpr ⟨eq.symm ▸ wy,hb,dj_low_relation_l Z ve sq fun _ h => ((sep _).mp h).2⟩
  obtain_dep ⟨P,_,hp⟩ := m.inject.1.2.2 H hb
  exact ⟨H,P,(cut.2 H P).mpr ⟨hl,hp⟩,(w.rect_read_l Z hp read).mp hit,fun i l => (read i l).mp⟩

/-- 无须对所有 B 中的表另行预留。函数来自 Y 即可把每条边送到已预留的关系中。 -/
theoremₛ Dj_family_d.restrict_wf_l {F} (raw : Dj_gap_raw_d η X Ξ j D E)
    (big : Dj_gap_raw_d η Y Y r C F) (wf : Wf_rel_d C F) : Wf_rel_d D E := by
  have inc p (pd : M.mem p D) : M.mem p C := by
    obtain_dep ⟨x,tag⟩ := (raw.domain p).mp pd
    have dl := (dom.read_l x.dom).mpr ⟨xy _ (m.inside _ x.low),m.low _ x.low,dj_low_ordinal_l m.limit.1 x.low⟩
    exact (big.domain p).mpr ⟨⟨x.dom,x.image,x.fn,x.pt,x.low,(cut.2 _ _).mpr ⟨dl,x.move⟩,x.index,
      sub _ x.member,x.graph.mono_target_l xy⟩,tag⟩
  intro S lo ne
  obtain_dep ⟨q,qs,min⟩ := wf S (fun p ps => inc p (lo p ps)) ne
  refine ⟨q,qs,?_⟩
  intro p ps pq
  have pd := lo p ps
  have qd := lo q qs
  obtain_dep ⟨x,px⟩ := (raw.domain p).mp pd
  obtain_dep ⟨y,qy⟩ := (raw.domain q).mp qd
  obtain_dep ⟨H,P,hp,hit,yes⟩ := m.restrict_test_l Z host xy sub dom cut ((raw.test_l px qy).mp pq)
  exact min p ps (big.edge.mpr ⟨inc p pd,inc q qd,x.fn,x.pt,y.fn,y.pt,H,P,px,qy,hp,hit,yes⟩)

end YesMetaZFC.SetTheory.InnerModel
