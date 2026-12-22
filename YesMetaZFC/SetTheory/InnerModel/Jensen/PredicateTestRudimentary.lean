import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestDefinition

/-! # 基本运算与编号图的层内项

任一基本运算都能在同一等级作用于三个项。特别地，对单射 f，
编号 y 的唯一原像由 ⋃{x | ⟨x,y⟩ ∈ f} 给出，域外的返回值无关紧要。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X B L c R n G H a b d f D v : M.Domain}

variable (k : M.Models KP) (o : Rd_sym) in
private set_predicate Ra_rud_wit_d / ra_rud_wit_m (T q w) in M using k,k.1,o :=
  ⟪∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, rd_triple0_sat_l(q,x,y,z) ∧ rd_graph_sat_l(x,y,z,w)⟫

private theoremₛ ra_rud_wit_delta_l {m} (o : Rd_sym) (T q w : Term m) : (ra_rud_wit_m o T q w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (rd_graph_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
  (closed : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)
include oa lev hs

/-- 把三元基本运算的三个输入合在一个参数中，供单槽查询使用。 -/
theoremₛ ra_rud_query_l (o : Rd_sym) :
    ∃ φ : Formula 1 2, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2),
        Formula.satisfies ρ φ ↔ ∃ x y z, Rd_triple_d (ρ.bound 1).val x y z ∧
          Rd_fun_d o x y z (ρ.bound 0).val := by
  have t := ja_base_l K oa lev hs.1.2.1
  let φ := ra_rud_wit_m o (.newest : Term 3) (.bound 2) (.bound 1)
  have hd : φ.IsDelta0 := ra_rud_wit_delta_l ..
  have cl : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  let P (q w : M.Domain) := ∃ T, M.mem T X ∧ Ra_rud_wit_d o T q w
  have read (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2) :
      Formula.satisfies ρ (.existsE (pr_base_m φ)) ↔ P (ρ.bound 1).val (ρ.bound 0).val := by
    have val (u : {x // M.mem x X}) : Formula.satisfies (ρ.push u) (pr_base_m φ) ↔
        Ra_rud_wit_d o u.val (ρ.bound 1).val (ρ.bound 0).val :=
      (pr_base_sat_l I k hs t.trans _ φ hd).trans (ra_rud_wit_sat_l k o _ .newest (.bound 2) (.bound 1))
    rw [Formula.satisfies_exists_iff]
    exact ⟨fun ⟨u,h⟩ => ⟨u.val,u.property,(val u).mp h⟩,fun ⟨u,ux,h⟩ => ⟨⟨u,ux⟩,(val ⟨u,ux⟩).mpr h⟩⟩
  refine ⟨.existsE (pr_base_m φ),.existsE (.bounded (.pure hd)),pr_base_closed_l φ cl,?_⟩
  intro ρ
  refine (read ρ).trans ⟨?_,?_⟩
  · rintro ⟨_,_,x,_,y,_,z,_,u,h⟩
    exact ⟨x,y,z,u,h⟩
  rintro ⟨x,y,z,code,h⟩
  obtain_dep ⟨T,tx,tr,qt⟩ := ja_transitive_enclosure_l Z lev (ρ.bound 1).property
  obtain_dep ⟨r,yz,xr⟩ := code
  obtain ⟨xt,rt⟩ := xr.mem_l M tr qt
  obtain ⟨yt,zt⟩ := yz.mem_l M tr rt
  exact ⟨T,tx,x,xt,y,yt,z,zt,⟨r,yz,xr⟩,h⟩

include hw closed well g

theoremₛ Ra_grade_d.rud_l (o : Rd_sym) :
    ∃ p, M.mem p X ∧ ∀ ⦃q x y z w⦄, M.mem q X → Rd_triple_d q x y z →
      Rd_fun_d o x y z w → Ra_tm_d k X G p q w := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨φ,pr,cl,read⟩ := ra_rud_query_l Z oa lev hs o
  let P (q w : M.Domain) := ∃ x y z, Rd_triple_d q x y z ∧ Rd_fun_d o x y z w
  obtain_dep ⟨p,px,run⟩ := g.partial_l Z hw oa lev closed well hs (D := P) pr cl read (by
    rintro _ _ _ _ _ _ ⟨_,_,_,u,h⟩ ⟨_,_,_,v,l⟩
    obtain ⟨rfl,rfl,rfl⟩ := u.unique_l v
    exact rd_fun_unique_l Z.1 h l)
  refine ⟨p,px,?_⟩
  rintro q x y z w qx ⟨r,yz,xr⟩ h
  obtain ⟨xx,rx⟩ := xr.mem_l M t.trans qx
  obtain ⟨yx,zx⟩ := yz.mem_l M t.trans rx
  exact run qx (t.closed o x y z xx yx zx w h) ⟨x,y,z,⟨r,yz,xr⟩,h⟩

theoremₛ Ra_grade_d.combine_l (o : Rd_sym) (ax : M.mem a X) (bx : M.mem b X) (dx : M.mem d X) :
    ∃ p, M.mem p X ∧ ∀ ⦃u x y z w⦄, Ra_tm_d k X G a u x → Ra_tm_d k X G b u y →
      Ra_tm_d k X G d u z → Rd_fun_d o x y z w → Ra_tm_d k X G p u w := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨q,qx,pair⟩ := t.pair_l k bx dx
  obtain_dep ⟨r,rx,triple⟩ := t.pair_l k ax qx
  obtain_dep ⟨l,lx,op⟩ := g.rud_l Z hw oa lev closed well hs o
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k rx lx
  refine ⟨p,px,?_⟩
  intro u x y z w hu hv hj val
  obtain_dep ⟨s,sx,yz⟩ := t.closed.pair_l k (hv.mem_l t.trans).2.2 (hj.mem_l t.trans).2.2
  obtain_dep ⟨v,vx,xs⟩ := t.closed.pair_l k (hu.mem_l t.trans).2.2 sx
  exact comp (triple hu (pair hv hj yz) xs) (op vx ⟨s,yz,xs⟩ val)

theoremₛ Ra_grade_d.inverse_l (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f D v) :
    ∃ p, M.mem p X ∧ ∀ ⦃x y⦄, Rd_entry_d x y f → Ra_tm_d k X G p y x := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨a,ax,con⟩ := t.const_l k fx
  obtain_dep ⟨b,bx,var⟩ := t.var_l k
  obtain_dep ⟨q,qx,fiber⟩ := g.combine_l Z hw oa lev closed well hs .fiber ax bx ax
  obtain_dep ⟨p,px,un⟩ := t.union_l k qx
  refine ⟨p,px,?_⟩
  intro x y xy
  have yx := (rd_entry_transitive_l t.trans fx xy).2
  obtain_dep ⟨B,hb⟩ := rd_fun_exists_l k .fiber f y f
  have single : M.IsSingletonOf B x :=
    fun z => (hb z).trans ⟨fun zy => inj.2 z x y zy xy,fun e => e.symm ▸ xy⟩
  exact un (fiber (con yx) (var yx) (con yx) hb) (ra_unwrap_l single)

end YesMetaZFC.SetTheory.InnerModel
