import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderGround

/-! # 由共尾的有界初等图恢复真实 Jensen 目标层

先把任意有限批新参数放在一个传递像界内，分别搬运旧层的原始操作池、
谓词小迹与有限生成证书。最后一项只用带谓词的有界初等性，不循环
预设目标已是 Jensen 层。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (r : Rd_sym) (p : M.Models KP) in
private set_predicate Dj_move_pool_d / dj_move_pool_m (B E) in M using p :=
  ⟪∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∃ v ∈ E, rd_graph_sat_l[r] (x,y,z,v)⟫

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m) (src : Dj_stage_d δ H W)
  (base : Dj_host_d δ H) (level : Ra_level_d W H) (anchor : M.mem δ H) (lx : Ra_level_d W H)
  (f : Ra_fin_map_d k H W T V m) (co : Ra_cofinal_d T m)
include anchor lx f co

theoremₛ move_anchor_pool_l {n : Nat} (y : Fin n → M.Domain) (ty : ∀ i, M.mem (y i) T) :
    ∃ B E, M.mem B H ∧ M.TransitiveSet B ∧ M.mem δ B ∧ Rd_entry_d B E m ∧
      M.TransitiveSet E ∧ ∀ i, M.mem (y i) E := by
  obtain_dep ⟨a,oa,lh⟩ := (show Ra_level_d W H from lx)
  obtain_dep ⟨U,uh,tu,du⟩ := ja_transitive_enclosure_l Z lh anchor
  have ex i := co (y i) (ty i)
  let b i := Classical.choose (ex i)
  have hit i := Classical.choose_spec (ex i)
  obtain_dep ⟨B,bh,tb,sub,all⟩ := rd_finite_enclosed_l k (ja_value_closed_l K oa lh).1 uh tu
      (List.ofFn b) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain_dep ⟨u,h,_⟩ := hit i
    exact ja_transitive_enclosure_l Z lh (f.inject.1.input_mem_of_pairMember h))
  obtain_dep ⟨E,_,be⟩ := f.inject.1.2.2 B bh
  have te := f.transitive be tb
  refine ⟨B,E,bh,tb,sub _ du,be,te,?_⟩
  intro i
  obtain_dep ⟨x,bx,yx⟩ := hit i
  exact te x ((f.member bx be).mp (all (b i) (List.mem_ofFn.mpr ⟨i,rfl⟩))) (y i) yx

include s

private theoremₛ move_rud_l : Rd_closed_d T := by
  obtain_dep ⟨a,oa,lh⟩ := (show Ra_level_d W H from lx)
  intro op x y z hx hy hz w hw
  let ξ : Fin 3 → M.Domain := Fin.cases x (Fin.cases y (fun _ => z))
  obtain_dep ⟨B,B',bh,tb,_,bb,_,all⟩ := move_anchor_pool_l Z anchor lx f co ξ
    (Fin.cases hx (Fin.cases hy (fun _ => hz)))
  obtain_dep ⟨E,he⟩ := rd_step_exists_l k B
  have eh := rd_step_closed_l k (ja_value_closed_l K oa lh).1 bh tb he
  obtain_dep ⟨E',et,ee⟩ := f.inject.1.2.2 E eh
  let ρ (u v : M.Domain) : Env M 2 := ⟨Fin.cases u (fun _ => v),fun _ => u⟩
  let φ : Formula 1 2 := dj_move_pool_m op (.bound 0) (.bound 1)
  have read u v : Formula.satisfies (ρ u v) φ ↔ Dj_move_pool_d op u v := by
    have kp := ZF.modelsKP Z
    balance [dj_move_pool_sat_l]
  have base : Dj_move_pool_d op B E := by
    intro p hp q hq r hr
    obtain_dep ⟨v,hv⟩ := rd_fun_exists_l k op p q r
    exact ⟨v,(he v).mpr (Or.inr ⟨op,p,q,r,hp,hq,hr,hv⟩),hv⟩
  have tr := s.delta (φ := φ) (.forallMem _ (.forallMem _ (.forallMem _ (.existsMem _ (rd_graph_delta_l ..)))))
    (dj_move_pool_m_freeClosed op _ _ rfl rfl) (ρ B E) (ρ B' E') (Fin.cases bb (fun _ => ee))
  obtain_dep ⟨v,hv,eq⟩ := ((read B' E').mp (tr.mp ((read B E).mpr base))) x (all 0) y (all 1) z (all 2)
  exact rd_fun_unique_l Z.1 eq hw ▸ s.target E' et v hv

private theoremₛ move_closed_l : Ra_closed_d V T := by
  have rud := s.move_rud_l Z anchor lx f co
  obtain_dep ⟨a,oa,lh⟩ := (show Ra_level_d W H from lx)
  refine ⟨rud,?_⟩
  intro x hx z hz
  obtain_dep ⟨B,E,bh,_,_,be,te,all⟩ := move_anchor_pool_l Z anchor lx f co (fun _ : Fin 1 => x) (fun _ => hx)
  obtain_dep ⟨P,hp⟩ := ra_cut_exists_l k W B
  obtain_dep ⟨Q,qt,pq⟩ := f.inject.1.2.2 P ((ja_value_closed_l K oa lh).2 B bh P hp)
  have cut := f.cut be pq hp
  obtain_dep ⟨L,lt,diff⟩ := rud.exists_l k .diff hx qt hx
  obtain_dep ⟨R,rt,back⟩ := rud.exists_l k .diff hx lt hx
  have eq : R = z := Z.1.eq_of_same_members _ _ fun i => by
    have a : M.mem i R ↔ M.mem i x ∧ ¬ M.mem i L := back i
    have b : M.mem i L ↔ M.mem i x ∧ ¬ M.mem i Q := diff i
    rw [a,b,ra_cut_iff_l.mp hz i]
    exact and_congr_right fun ix =>
      ⟨fun n => (cut.1 i (Classical.byContradiction fun nq => n ⟨ix,nq⟩)).2,
        fun iv h => h.2 (cut.2 i (te x (all 0) i ix) iv)⟩
  exact eq ▸ rt

theoremₛ move_anchor_level_l (wh : M.MemberSubset W H) (vt : M.MemberSubset V T) :
    Ra_level_d V T := by
  obtain_dep ⟨ω,hw,_⟩ := KPi.exists_omega_l K
  obtain_dep ⟨a,oa,lh⟩ := (show Ra_level_d W H from lx)
  obtain_dep ⟨c,R,sx⟩ := spred_exists_l I Z ⟨δ,anchor⟩ wh
  obtain_dep ⟨d,dt,_⟩ := f.inject.1.2.2 δ anchor
  obtain_dep ⟨e,S,sy⟩ := spred_exists_l I Z ⟨d,dt⟩ vt
  have g := f.s0_l Z lx s.target sx sy
  apply ra_covered_level_l Z s.target (s.move_closed_l Z anchor lx f co)
  intro y hy
  obtain_dep ⟨U,B,ub,yb⟩ := co y hy
  have uh := f.inject.1.input_mem_of_pairMember ub
  have bt := f.inject.1.output_mem_of_pairMember ub
  obtain ⟨ρ,hρ,cert⟩ := pr_generation_pool_total_l I Z hw sx oa lh uh
  have ex i := f.inject.1.2.2 (ρ.bound i).val (ρ.bound i).property
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 8 :=
    ⟨fun i => ⟨Classical.choose (ex i),(Classical.choose_spec (ex i)).1⟩,fun _ => ⟨B,bt⟩⟩
  have graph i : M.PairMember I (ρ.bound i).val (η.bound i).val m := (Classical.choose_spec (ex i)).2
  have eq : (η.bound 7).val = B := f.inject.1.1.2 _ _ _ (graph 7) (hρ.symm ▸ ub)
  exact pr_generation_pool_sound_l I Z hw sy s.target η
    ((g.source pr_generation_pool_m pr_generation_pool_closed_l pr_generation_pool_delta_l ρ η graph).mp cert)
    (eq.symm ▸ yb)

omit anchor lx s in
include src in
theoremₛ move_pool_l {n : Nat} (y : Fin n → M.Domain) (ty : ∀ i, M.mem (y i) T) :
    ∃ B E, M.mem B H ∧ M.TransitiveSet B ∧ M.mem δ B ∧ Rd_entry_d B E m ∧
      M.TransitiveSet E ∧ ∀ i, M.mem (y i) E :=
  move_anchor_pool_l Z src.index src.level f co y ty

omit anchor lx in
include base level in
theoremₛ move_host_level_l
    (wh : M.MemberSubset W H) (vt : M.MemberSubset V T) : Ra_level_d V T :=
  s.move_anchor_level_l Z base.1 level f co wh vt

omit anchor lx in
include src in
theoremₛ move_level_l
    (wh : M.MemberSubset W H) (vt : M.MemberSubset V T) : Ra_level_d V T :=
  s.move_anchor_level_l Z src.index src.level f co wh vt

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
