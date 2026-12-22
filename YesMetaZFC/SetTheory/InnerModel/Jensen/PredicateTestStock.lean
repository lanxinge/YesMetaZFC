import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestArguments
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestGraphs

/-! # 作为提升代表的有限项限制图

Ξ 收集宏后继中由本级项逐点给出的图。一个项在每个层内定义域上都有
完整限制图，且同一个项可直接用于更大的定义域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X Y γ L c R n G H Ξ f v p : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_stock_d / ra_stock_m (X Y G Ξ) in M using k,k.1 :=
  ⟪∀ f, f ∈ Ξ ↔ f ∈ Y ∧ ∃ p ∈ X, ∀ i y, rd_entry0_sat_l(i,y,f) → Ra_tm_d(X,G,p,i,y)⟫

variable (e : Extensional M) in
private set_predicate Ra_eval_row_d / ra_eval_row_m (i y p X H) bound in M using e :=
  ⟪∃ q ∈ X, kpair0_sat_l(q,p,i) ∧ rd_entry0_sat_l(q,y,H)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ra_stock_exists_l (X Y G : M.Domain) : ∃ Ξ, Ra_stock_d k X Y G Ξ := by
  obtainₛ Ξ,read := ⟪f ∈ Y | ∃ p ∈ X, ∀ i y, rd_entry0_sat_l(i,y,f) → Ra_tm_d(X,G,p,i,y)⟫
  exact ⟨Ξ,read⟩

theoremₛ Ra_stock_d.sub_l {l : M.Models KP} (h : Ra_stock_d l X Y G Ξ) : M.MemberSubset Ξ Y :=
  fun _ e => ((h _).mp e).1

theoremₛ Ra_stock_d.extend_l (oa : M.IsOrdinal α) (lev : Ja_value_d A α X) (step : Ja_step_d A X Y)
    (t : Ra_base_d X) (eval : Ra_tm_graph_d k X G H)
    (hy : M.mem H Y) (h : Ra_stock_d k X Y G Ξ) (vx : M.mem v X) (px : M.mem p X) :
    ∃ f, M.mem f Ξ ∧ Fn0_d v X f ∧ ∀ i y, Rd_entry_d i y f → Ra_tm_d k X G p i y := by
  obtain_dep ⟨β,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l K A β
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lev lw)
  have ⟨_,sub,xy⟩ := ja_step_spec_l K step
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_eval_row_m
    delta0 := deltaₛ .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)) }
  let σ : Env M 3 := ⟨Fin.cases p (Fin.cases X (fun _ => H)),fun _ => X⟩
  have read y i : φ.denote σ y i ↔ Ra_eval_row_d i y p X H := readₛ ra_eval_row_sat_l Z.1 _
  obtain_dep ⟨f,fy,ff,rows⟩ := ja_uniform_l Z ob lw (sub _ vx) xy φ σ
    (Fin.cases (sub p px) (Fin.cases xy (fun _ => hy))) (by
      intro i iv
      have ix := t.trans v vx i iv
      obtain_dep ⟨q,qx,pair⟩ := t.closed.pair_l k px ix
      obtain_dep ⟨y,yx,qy⟩ := eval.1.2.2 q qx
      exact ⟨y,yx,(read y i).mpr ⟨q,qx,pair,qy⟩⟩)
  have val i y (iy : Rd_entry_d i y f) : Ra_tm_d k X G p i y := by
    obtain_dep ⟨_,_,pair,edge⟩ := (read y i).mp (rows i y iy)
    exact (eval.2 _ y edge).read_l px (t.trans v vx i (ff.bound_l iy).1) pair
  exact ⟨f,(h f).mpr ⟨fy,p,px,val⟩,ff,val⟩

variable (e : Extensional M) in
private set_predicate Ra_apply_wit_d / ra_apply_wit_m (T q y) in M using e :=
  ⟪∃ f ∈ T, ∃ i ∈ T, ∃ v ∈ T, kpair0_sat_l(q,f,i) ∧ fn0_sat_l(v,T,f) ∧ rd_entry0_sat_l(i,y,f)⟫

private theoremₛ ra_apply_wit_delta_l {m} (T q y : Term m) : (ra_apply_wit_m T q y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (fn0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include hw oa lev og ord hs g

/-- 读一张层内函数图的取值。应用于重标所用的低层投影。 -/
theoremₛ Ra_grade_d.apply_l (vx : M.mem v X) (fx : M.mem f X) (fn : Fn0_d v X f) :
    ∃ p, M.mem p X ∧ ∀ i y, Rd_entry_d i y f → Ra_tm_d k X G p i y := by
  have t := ja_base_l K oa lev hs.1.2.1
  let φ := ra_apply_wit_m (.newest : Term 3) (.bound 2) (.bound 1)
  have hd : φ.IsDelta0 := ra_apply_wit_delta_l ..
  have cl : φ.FreeClosed := ra_apply_wit_m_freeClosed _ _ _ rfl rfl rfl
  let D (q y : M.Domain) := ∃ T, M.mem T X ∧ Ra_apply_wit_d T q y
  have read (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
      Formula.satisfies ρ (.existsE (pr_base_m φ)) ↔ D (ρ.bound 1).val (ρ.bound 0).val := by
    have val (u : {x // M.mem x X}) : Formula.satisfies (ρ.push u) (pr_base_m φ) ↔
        Ra_apply_wit_d u.val (ρ.bound 1).val (ρ.bound 0).val :=
      (pr_base_sat_l I k hs t.trans _ φ hd).trans (ra_apply_wit_sat_l Z.1 _ .newest (.bound 2) (.bound 1))
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,(val u).mp h⟩,fun ⟨u,ux,h⟩ => ⟨⟨u,ux⟩,(val ⟨u,ux⟩).mpr h⟩⟩
  obtain_dep ⟨a,ax,run⟩ := g.partial_l Z hw oa lev
      (ja_value_closed_l K oa lev) (ra_order_coherence_l K og ord).2.1 hs (D := D)
    (.existsE (.bounded (.pure hd))) (pr_base_closed_l φ cl) read (by
      rintro _ y z _ _ _ ⟨_,_,_,_,_,_,_,_,s,sn,iy⟩ ⟨_,_,_,_,_,_,_,_,r,_,iz⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M s r
      exact (fn0_function_l k sn).1.2 _ y z iy iz)
  obtain_dep ⟨b,bx,var⟩ := t.var_l k
  obtain_dep ⟨r,rx,pair⟩ := t.prefix_l k fx bx
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k rx ax
  obtain_dep ⟨w,wx,fv⟩ := t.closed.pair_l k fx vx
  obtain_dep ⟨T,tx,tr,wt⟩ := ja_transitive_enclosure_l Z lev wx
  obtain ⟨ft,vt⟩ := fv.mem_l M tr wt
  have nt := fn.retarget_l (C := T) (fun _ _ e => (rd_entry_transitive_l tr ft e).2)
  refine ⟨p,px,?_⟩
  intro i y iy
  have it := tr v vt i (fn.bound_l iy).1
  have ix := t.trans T tx i it
  obtain_dep ⟨q,qx,fi⟩ := t.closed.pair_l k fx ix
  exact comp (pair (var ix) fi) (run qx (fn.bound_l iy).2 ⟨T,tx,f,ft,i,it,v,vt,fi,nt,iy⟩)

end YesMetaZFC.SetTheory.InnerModel
