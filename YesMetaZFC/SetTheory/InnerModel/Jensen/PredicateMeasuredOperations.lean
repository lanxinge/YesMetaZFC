import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredLayer

/-! # 在实际宏后继中合成程序

下列存在式同时给出程序行及其逐点等式。每个新图都先在 Y 内构造，
再按最小闭集的规则取得等级。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Ra_measured_m
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n m F G p x y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ identity_l (nw : M.mem n ω) :
    ∃ F, Rd_entry_d n F P ∧ ∀ x, M.mem x W → Rd_entry_d x x F := by
  obtain_dep ⟨F,fy,id⟩ := (t.tables_l Z).id_graph_l k
  exact ⟨F,t.ops.closed_l n nw F fy id.1 (.inr (.inl id)),id.2⟩

theoremₛ coord_l (nw : M.mem n ω) (left : Bool) :
    ∃ F, Rd_entry_d n F P ∧ Ra_coord_graph_d left W F := by
  obtain_dep ⟨F,fy,c⟩ := (t.tables_l Z).coord_l k left
  refine ⟨F,t.ops.closed_l n nw F fy c.1 (.inr (.inr ?_)),c⟩
  cases left
  · exact .inr (.inl c)
  · exact .inl c

theoremₛ zip_l (nf : Rd_entry_d n F P) (ng : Rd_entry_d n G P) :
    ∃ H, Rd_entry_d n H P ∧ ∀ ⦃x a b p⦄, Rd_entry_d x a F → Rd_entry_d x b G →
      KPair_d M p a b → Rd_entry_d x p H := by
  obtain ⟨nw,fy,f⟩ := t.ops.bound_l nf
  obtain ⟨_,gy,g⟩ := t.ops.bound_l ng
  obtain_dep ⟨H,hy,h⟩ := (t.tables_l Z).zip_l k fy gy f g
  refine ⟨H,t.ops.closed_l n nw H hy h.1 ?_,fun _ _ _ _ => h.value_l k f g⟩
  exact .inr (.inr (.inr (.inr (.inl ⟨F,fy,nf,.inr (.inr ⟨G,gy,ng,.inl h⟩)⟩))))

theoremₛ comp_l (nf : Rd_entry_d n F P) (ng : Rd_entry_d n G P) :
    ∃ H, Rd_entry_d n H P ∧ ∀ ⦃x y z⦄, Rd_entry_d x y F → Rd_entry_d y z G → Rd_entry_d x z H := by
  obtain ⟨nw,fy,f⟩ := t.ops.bound_l nf
  obtain ⟨_,gy,g⟩ := t.ops.bound_l ng
  obtain_dep ⟨H,hy,h⟩ := (t.tables_l Z).comp_l k fy gy f g
  refine ⟨H,t.ops.closed_l n nw H hy h.1 ?_,fun _ _ _ e => (h.value_l f g e).mpr⟩
  exact .inr (.inr (.inr (.inr (.inl ⟨F,fy,nf,.inr (.inr ⟨G,gy,ng,.inr h⟩)⟩))))

theoremₛ quant_l (nf : Rd_entry_d n F P) : ∃ G, Rd_entry_d n G P ∧ Ra_qgraph_d d U W F G := by
  obtain ⟨nw,fy,_⟩ := t.ops.bound_l nf
  obtain_dep ⟨G,gy,q⟩ := (t.tables_l Z).quant_graph_l k (ja_step_spec_l K t.step).1.2
    t.tall t.endpoint (t.enclosed_l Z nf)
  exact ⟨G,t.ops.closed_l n nw G gy q.1 (.inr (.inr (.inr (.inr (.inl ⟨F,fy,nf,.inl q⟩))))),q⟩

theoremₛ return_l (nf : Rd_entry_d n F P) : ∃ G, Rd_entry_d n G P ∧ Ra_rgraph_d d U W F G := by
  obtain ⟨nw,fy,f⟩ := t.ops.bound_l nf
  obtain_dep ⟨G,gy,r⟩ := (t.tables_l Z).return_graph_l k (ja_step_spec_l K t.step).1.2
    t.tall t.endpoint (t.enclosed_l Z nf) t.meet f
  exact ⟨G,t.ops.closed_l n nw G gy r.1 (.inr (.inr (.inr (.inr
    (.inl ⟨F,fy,nf,.inr (.inl r)⟩))))),r⟩

theoremₛ minimum_l (nf : Rd_entry_d n F P) (mw : M.mem m ω) (nm : M.mem n m) :
    ∃ G, Rd_entry_d m G P ∧ Ra_mgraph_d W t.L F G := by
  have fy := t.mem_l Z nf
  have ly := t.order_l Z
  obtain_dep ⟨G,gy,r⟩ := (t.tables_l Z).min_graph_l k ⟨ly,ja_transitive_enclosure_l Z t.outer ly⟩
    (t.well_l Z) (t.enclosed_l Z nf)
  exact ⟨G,t.ops.closed_l m mw G gy r.1 (.inr (.inr (.inr (.inr
    (.inr ⟨n,nm,.inr ⟨F,fy,nf,r⟩⟩))))),r⟩

/-- 将 F(⟨p,⟨x,y⟩⟩) 改成以 ⟨p,x⟩ 和 y 为实参，供三个量词直接调用。 -/
theoremₛ curry_l (nf : Rd_entry_d n F P) :
    ∃ G, Rd_entry_d n G P ∧ ∀ ⦃p x y a b⦄, M.mem a W → M.mem b W →
      KPair_d M a p x → KPair_d M b x y → (Ra_pos_d W G a y ↔ Ra_pos_d W F p b) := by
  have nw := (t.ops.bound_l nf).1
  obtain_dep ⟨l,nl,left⟩ := t.coord_l Z nw true
  obtain_dep ⟨r,nr,right⟩ := t.coord_l Z nw false
  obtain_dep ⟨i,ni,ll⟩ := t.comp_l Z nl nl
  obtain_dep ⟨j,nj,lr⟩ := t.comp_l Z nl nr
  obtain_dep ⟨v,nv,jr⟩ := t.zip_l Z nj nr
  obtain_dep ⟨u,nu,iv⟩ := t.zip_l Z ni nv
  obtain_dep ⟨G,ng,run⟩ := t.comp_l Z nu nf
  refine ⟨G,ng,?_⟩
  intro p x y a b aw bw pa xb
  have base := t.base_l Z
  obtain_dep ⟨s,sw,ay⟩ := base.closed.pair_l k aw (xb.mem_l M base.trans bw).2
  obtain_dep ⟨q,qw,pb⟩ := base.closed.pair_l k (pa.mem_l M base.trans aw).1 bw
  have sa : Rd_entry_d s a l := left.value_l sw ay
  have sq := iv (ll sa (left.value_l aw pa)) (jr (lr sa (right.value_l aw pa)) (right.value_l sw ay) xb) pb
  obtain_dep ⟨z,_,qz⟩ := (t.bound_l Z nf).2.1 q qw
  exact (Ra_pos_d.read_l base.trans (fn0_function_l k (t.bound_l Z ng)) ay (run sq qz)).trans
    (Ra_pos_d.read_l base.trans (fn0_function_l k (t.bound_l Z nf)) pb qz).symm

end YesMetaZFC.SetTheory.InnerModel.Ra_measured_m
