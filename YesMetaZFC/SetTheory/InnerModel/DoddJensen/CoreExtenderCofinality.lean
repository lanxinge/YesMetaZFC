import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderLimit

/-! # 最小下降界在 K 中的共尾度

共尾度较大时首个代表的值域已经有界。共尾度较小时，在 K 中逐点选择
短共尾列的指标。其像在首个坐标处的值仍是固定点，给出统一上界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η R S B P o : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

private set_predicate Dj_bound_index_d / dj_bound_index_m (a f c t i) in M :=
  ⟪∃ x ∈ a, ∃ y ∈ a, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(t,y,c) ∧ x ∈ y⟫

variable {d : D.Domain} (r : Dj_region_map_d k ω d.val X δ Y j)
  (fix : ∀ i, M.mem i d.val → Rd_entry_d i i j)
include r fix

private theoremₛ dj_short_index_l {a b c}
    (bd : D.mem b d) (co : D.IsCofinalOrdinalSequence J c b a)
    (cf : Dj_core_d k ω f) (fn : Fn0_d d.val a.val f) (xd : M.mem ξ δ) :
    ∃ v, M.mem v a.val ∧ Dj_term_bound_d j ξ f v := by
  have im := dj_core_inner_l Z ω
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ dj_bound_index_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ : Env M 3 := ⟨Fin.cases a.val (Fin.cases f (fun _ => c.val)),fun _ => f⟩
  have read t i : φ.denote ρ t i ↔ Dj_bound_index_d a.val f c.val t i := readₛ dj_bound_index_sat_l Z.1 ..
  obtain_dep ⟨g,cg,gn,choose⟩ := d.property.uniform_l C hw b.property φ ρ
    (Fin.cases a.property (Fin.cases cf (fun _ => c.property))) (by
      intro i id
      obtain_dep ⟨x,xa,ix⟩ := fn.2.1 i id
      obtain_dep ⟨R,ran,un⟩ := co.isLimit.2.2
      obtain_dep ⟨y,yr,xy⟩ := (un ⟨x,a.property.transitive_l Z xa⟩).mp xa
      obtain_dep ⟨t,ty⟩ := (ran y).mp yr
      have seq := co.isSetFunctionFromTo
      exact ⟨t.val,seq.input_mem_of_pairMember ty,(read t.val i).mpr ⟨x,xa,y.val,
        seq.output_mem_of_pairMember ty,ix,KP.kp_edge_image_l l k e im.inj im.full ty,xy⟩⟩)
  obtainₛ Q, sq := ⟪d.val ×ₖ d.val⟫
  have gx := r.agree_l C sq g cg (.inr (by
    intro p pg
    obtain_dep ⟨i,id,y,yb,tag⟩ := gn.1 p pg
    exact (sq p).mpr ⟨i,id,y,r.limit.1.transitive b.val bd y yb,tag⟩))
  obtain_dep ⟨h,_,gh⟩ := r.inject.1.2.2 g gx
  let p := fn0_m (.newest : Term 3) (.bound 1) (.bound 2)
  let η (x y : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases b.val (fun _ => y)),fun _ => x⟩
  have test x y : Formula.satisfies (η x y) p ↔ Fn0_d x b.val y := fn0_sat_l Z.1 ..
  have law := r.delta (p := p) (fn0_delta_l ..) (by simp -implicitDefEqProofs [p])
    (η d.val g) (η δ h) (Fin.cases r.move (Fin.cases (fix b.val bd) (fun _ => gh)))
  obtain_dep ⟨t,tb,xt⟩ := ((test δ h).mp (law.mp ((test _ _).mpr gn))).2.1 ξ xd
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let σ (u : M.Domain) : Env M 2 := ⟨Fin.cases t (fun _ => u),fun _ => u⟩
  have sat u i : ψ.denote (σ u) i ↔ Rd_entry_d i t u := readₛ rd_entry0_sat_l Z.1 ..
  have td := r.limit.1.transitive b.val bd t tb
  obtain_dep ⟨U,V,uv,before,after⟩ := r.separate_l Z r.move ψ (σ g) (σ h)
    (Fin.cases (fix t td) (fun _ => gh))
  obtain_dep ⟨v,va,tv⟩ := co.isSetFunctionFromTo.2.2 ⟨t,b.property.transitive_l Z tb⟩ tb
  have seq := KP.kp_function_from_to_image_l l k e im.inj im.full co.isSetFunctionFromTo
  refine ⟨v.val,va,U,V,uv,(after ξ).mpr ⟨xd,(sat h ξ).mpr xt⟩,fun i iu => ?_⟩
  have it := (sat g i).mp ((before i).mp iu).2
  obtain_dep ⟨x,_,y,_,ix,ty,xy⟩ := (read t i).mp (choose i t it)
  exact ⟨x,seq.1.2 t y v.val ty (KP.kp_edge_image_l l k e im.inj im.full tv) ▸ xy,ix⟩

theoremₛ Dj_long_desc_d.cofinality_l {a} (oa : M.IsOrdinal a.val)
    (desc : Dj_long_desc_d k ω d.val j δ a.val)
    (min : ∀ b, M.mem b a.val → ¬ Dj_long_desc_d k ω d.val j δ b) : D.IsCofinality J d a := by
  have lim := desc.limit_l C hw r oa min
  have im := dj_core_inner_l Z ω
  have la := (KP.kp_limit_image_l l k e im.inj im.full (a := a)).mpr lim
  obtain_dep ⟨b,cf⟩ := ZF.cofinality_exists_l J W la
  obtain_dep ⟨F,T,chain⟩ := desc
  obtain_dep ⟨o,zero,ow⟩ := hw.1.1
  obtain_dep ⟨L,fn⟩ := chain.2.1
  obtain_dep ⟨f,_,of'⟩ := fn.2.1 o ow
  obtain_dep ⟨ξ,xd,ox⟩ := chain.1.2.1 o ow
  obtain ⟨hf,fa⟩ := chain.2.2.1 o f of'
  have high u (ua : M.mem u a.val) (bound : Dj_term_bound_d j ξ f u) :=
    min u ua (chain.clip_l C hw r.toDj_frame_d zero of' ox (oa.mem ua) bound r.limit.1)
  have od := (KP.kp_ord_image_l l k e im.inj im.full (a := d)).mpr r.limit.1
  rcases KP.ordinal_trichotomy_l l od cf.1.1 with eq | db | bd
  · exact eq.symm ▸ cf
  · let z : D.Domain := ⟨f,hf⟩
    have ff := dj_function_read_l Z hw (a := d) (b := a) (h := z) fa
    obtainₛ R, ran := ⟪ranₛ(z)⟫ via W,ff
    obtain_dep ⟨u,ua,bound⟩ := (cf.range_bounded_of_domain_mem W J db ff ran).exists_bound
    obtain_dep ⟨v,va,uv⟩ := la.2.2 u ua
    exfalso
    refine high v.val va ⟨d.val,δ,r.move,xd,fun i id => ?_⟩
    let t : D.Domain := ⟨i,d.property.transitive_l Z id⟩
    obtain_dep ⟨y,_,ty⟩ := ff.2.2 t id
    have yv := (bound y ((ran y).mpr ⟨t,ty⟩)).elim (fun eq => eq.symm ▸ uv)
      ((la.1.mem va).transitive u uv y)
    exact ⟨y.val,yv,KP.kp_edge_image_l l k e im.inj im.full ty⟩
  · obtain_dep ⟨c,seq⟩ := cf.hasCofinalSequence
    obtain_dep ⟨v,va,hit⟩ := dj_short_index_l C hw r fix bd seq hf fa xd
    exact (high v va hit).elim

end YesMetaZFC.SetTheory.InnerModel
