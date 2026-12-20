import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseHeight
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseReserve

/-! # 从壳内任一迭代站恢复短鼠的根

在目标站上以原生成段和参数像取规范壳。其坍塌还原原鼠，且恢复记录
可以在包含该站的反射壳内计算。此处无须整个迭代历史属于反射壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η s i b Y V B : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_restore_d / dj_restore_m (ω) in M using k,k.1,(kp_pair_l k) :=
  ⟪Dj_stage_rules_d(ω) ∧
    ∀ b Y V, Dj_iterable_d(b,Y,V) → V ⊆ Y →
      ∀ γ ∈ b, ∀ ρ ∈ b, KP.succ0_sat_l(ρ,γ) → ∀ q ∈ Y, Finite_d(ω,q) →
        (∀ x ∈ q, KP.ord0_sat_l(x)) → ∃ A, Dj_recover_d(ω,A,b,Y,V,ρ,q)⟫

theoremₛ dj_restore_l (C : M.Models ZFC) (hw : M.IsOmega ω) :
    Dj_restore_d (ZF.modelsKP (ZFC.models_zf_l C)) ω := by
  let Z := ZFC.models_zf_l C
  refine ⟨dj_stage_rules_l Z hw,?_⟩
  intro b Y V it sub γ gb ρ rb step q qy fin ord
  obtain_dep ⟨A,basis⟩ := dj_basis_exists_l C hw (it.stage_l Z).ordinal
  exact ⟨A,basis.recover_l Z hw it sub gb step rb qy fin ord⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 有限参数逐点搬运，原生成段不动。 -/
theoremₛ Dj_mouse_at_d.origin_l (hw : M.IsOmega ω) (short : Dj_short_d k ω η s)
    (pos : Dj_mouse_at_d k s i b Y V) :
    ∃ γ ρ q, M.SuccessorOf ρ γ ∧ M.mem ρ b ∧ M.mem q Y ∧ Finite_d I ω q ∧
      (∀ x, M.mem x q → M.IsOrdinal x) ∧ Dj_origin_d k ω b Y V ρ q s := by
  obtain_dep ⟨D,X,U,γ,ρ,p,tag,m,_,step,gen⟩ := short
  obtain_dep ⟨_,_,_,code,α,L,Q,G,K,H,d,S,ia,rec',tip⟩ := pos
  obtain ⟨rfl,rfl,rfl⟩ := rd_triple_injective_l tag code
  have h := (dj_history0_iff_l k).mp rec'
  obtainₛ z,zero := ⟪∅[M]⟫
  have hi := ia.predecessor_mem
  have oz := h.diagram.order.ordinal
  have hz := oz.empty_mem_of_nonempty k ⟨i,hi⟩ zero
  obtain_dep ⟨c,R,root⟩ := h.root_at_l ⟨i,hi⟩ zero
  obtain_dep ⟨f,leg⟩ := h.map_l hz hi ((oz.compare_eq_l Z.1 hz hi).imp_right fun t => t.resolve_right (zero i))
  obtain_dep ⟨q,_,_,_,_,_,_,rr,pq,fin,ord,_⟩ := h.generator_range_l Z hw leg root tip gen
  have src := h.trace_model_l Z m.2.2.1 root
  have dst := h.trace_model_l Z m.2.2.1 tip
  have emb := (h.elementary_l Z).arrows z i f c X U R d Y V S leg root.2.2.1 tip.2.2.1 src.2 dst.2
  have db := h.critical _ _ _ _ _ leg root.1 tip.1
  have st := m.2.1.stage_l Z
  exact ⟨γ,ρ,q,step,(h.mem_iff_l leg rr db).mp gen.1,emb.inject.1.output_mem_of_pairMember pq,fin,ord,
    D,X,U,p,f,tag,st,m.2.2.1,gen,⟨c,R,d,S,src.2,dst.2,emb⟩,db,pq,
    fun x xr => h.fixed_l Z leg root.1 (st.ordinal.transitive ρ gen.1 x xr)⟩

variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "N" => rt_model_l B ne
variable (l : N.Models KPi)
local_alias "p" => (KPi.models_iff_l.mp l).1
include tr

theoremₛ Dj_restore_d.root_l {o : N.Domain} (hw : M.IsOmega o.val) (rules : Dj_restore_d p o)
    (short : Dj_short_d k o.val η s) (pos : Dj_mouse_at_d k s i b Y V)
    (yb : M.mem Y B) (vb : M.mem V B) : M.mem s B := by
  obtain ⟨it,sub⟩ := pos.stage_l Z short.mouse_l
  have st := it.stage_l Z
  let d : N.Domain := ⟨b,tr Y yb b st.index⟩
  let x : N.Domain := ⟨Y,yb⟩
  let u : N.Domain := ⟨V,vb⟩
  have ux : N.MemberSubset u x := fun y hy => sub y.val hy
  have native := (rules.1.iterable_l Z tr ne l (D := d) ux it).2
  obtain_dep ⟨γ,ρ,q,step,rb,qy,fin,ord,origin⟩ := pos.origin_l Z hw short
  let r : N.Domain := ⟨ρ,tr b d.property ρ rb⟩
  let g : N.Domain := ⟨γ,tr ρ r.property γ step.predecessor_mem⟩
  let a : N.Domain := ⟨q,tr Y yb q qy⟩
  obtain_dep ⟨A,found⟩ := rules.2 d x u native ux g (st.ordinal.transitive ρ rb γ step.predecessor_mem)
    r rb ((rt_successor_l tr ne Z.1 r g).mpr step) a qy (rt_finite_set_l tr ne p Z hw fin)
    (fun y hy => (rt_ordinal_iff_l tr ne k y).mpr (ord y.val hy))
  exact tr A.val A.property s (found.read_l Z tr ne p hw st origin)

end YesMetaZFC.SetTheory.InnerModel
