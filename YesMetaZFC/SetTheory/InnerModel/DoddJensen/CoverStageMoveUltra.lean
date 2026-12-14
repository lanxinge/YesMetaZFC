import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveLevel

/-! # 新域全部子集上的超滤律

局部超滤判定由两步原始闭包提供所有交见证。先把任意待检参数放在
同一传递像界内，再用实际截面等式，故结论不限于图的值域。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_bounded_map_d
variable (s : Dj_bounded_map_d H T m) (src : Dj_stage_d δ H W)
  (f : Ra_fin_map_d k H W T V m) (co : Ra_cofinal_d T m) (dd : Rd_entry_d δ d m)
  (vt : M.MemberSubset V T)
include Z f

theoremₛ move_cut_l (lev : Ra_level_d W H) {B L} (bh : M.mem B H) (bl : Rd_entry_d B L m) :
    ∃ P Q, Ra_cut_d W B P ∧ Rd_entry_d P Q m ∧ Ra_cut_d V L Q := by
  obtain_dep ⟨a,oa,lh⟩ := lev
  obtain_dep ⟨P,hp⟩ := ra_cut_exists_l k W B
  obtain_dep ⟨Q,_,pq⟩ := f.inject.1.2.2 P ((ja_value_closed_l K oa lh).2 B bh P hp)
  exact ⟨P,Q,hp,pq,f.cut bl pq hp⟩

theoremₛ move_mark_l (lev : Ra_level_d W H) {x y} (xy : Rd_entry_d x y m) :
    M.mem x W ↔ M.mem y V := by
  obtain_dep ⟨a,oa,lh⟩ := lev
  obtain_dep ⟨B,bh,_,xb⟩ := ja_transitive_enclosure_l Z lh (f.inject.1.input_mem_of_pairMember xy)
  obtain_dep ⟨L,_,bl⟩ := f.inject.1.2.2 B bh
  obtain_dep ⟨P,Q,hp,pq,hq⟩ := move_cut_l Z f ⟨a,oa,lh⟩ bh bl
  exact ⟨fun a => (hq.1 _ ((f.member xy pq).mp (hp.2 _ xb a))).2,
    fun b => (hp.1 _ ((f.member xy pq).mpr (hq.2 _ ((f.member xy bl).mp xb) b))).2⟩

include s src co dd

private theoremₛ move_ultra_pool_l {n} (y : Fin n → M.Domain) (hy : ∀ i, M.mem (y i) T) :
    ∃ B' P' Q', Dj_local_ultra_d d B' P' Q' ∧ (∀ i, M.mem (y i) B') ∧
      Ra_cut_d V B' P' ∧ M.MemberSubset Q' V := by
  obtain_dep ⟨a,oa,lh⟩ := src.level
  have cl := (ja_value_closed_l K oa lh).1
  obtain_dep ⟨B,B',bh,tb,_,bb,_,inside⟩ := move_pool_l Z src f co y hy
  obtain_dep ⟨E,he⟩ := rd_step_exists_l k B
  have eh := rd_step_closed_l k cl bh tb he
  obtain_dep ⟨L,hl⟩ := rd_step_exists_l k E
  have ih := rd_step_closed_l k cl eh (rd_step_transitive_l Z.1 tb he) hl
  obtain_dep ⟨L',_,ll⟩ := f.inject.1.2.2 L ih
  obtain_dep ⟨P,P',hp,pp,hp'⟩ := move_cut_l Z f src.level bh bb
  obtain_dep ⟨Q,Q',hq,qq,hq'⟩ := move_cut_l Z f src.level ih ll
  let ρ (a b c e : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,e].get i,fun _ => a⟩
  have tr := s.delta (dj_local_ultra_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3))
    (dj_local_ultra_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ρ δ B P Q) (ρ d B' P' Q')
    (Fin.cases dd (Fin.cases bb (Fin.cases pp (Fin.cases qq (fun i => i.elim0)))))
  have h := dj_local_ultra_l Z s.source bh ih src.ultra he hl hp hq
  exact ⟨B',P',Q',(dj_local_ultra_sat_l (ρ d B' P' Q') _ _ _ _).mp
    (tr.mp ((dj_local_ultra_sat_l (ρ δ B P Q) _ _ _ _).mpr h)),inside,hp',fun _ a => (hq'.1 _ a).2⟩

include vt in
theoremₛ move_ultra_l : Sf_ultra_d T d V := by
  have pair x y (hx : M.mem x T) (hy : M.mem y T) :=
    s.move_ultra_pool_l Z src f co dd (Fin.cases x (fun _ : Fin 1 => y)) (Fin.cases hx (fun _ => hy))
  have one x (hx : M.mem x V) : M.MemberSubset x d ∧ ∃ t, M.mem t x := by
    obtain_dep ⟨_,_,_,h,all,cut,_⟩ := pair x x (vt _ hx) (vt _ hx)
    have ⟨sub,ne⟩ := h.1 x (cut.2 x (all 0) hx)
    exact ⟨sub,ne.imp fun _ a => a.1⟩
  refine ⟨⟨fun x hx => (one x hx).1,(move_mark_l Z f src.level dd).mp src.ultra.base.top,?_⟩,
    fun x hx => (one x hx).2,?_,?_⟩
  · intro x y hx hy
    obtain_dep ⟨_,_,_,h,all,cut,sub⟩ := pair x y (vt _ hx) (vt _ hy)
    obtain_dep ⟨z,hz,zx,zy⟩ := h.2.1 x (cut.2 x (all 0) hx) y (cut.2 y (all 1) hy)
    exact ⟨z,sub _ hz,zx,zy⟩
  · intro x y hx hy yd xy
    obtain_dep ⟨_,_,_,h,all,cut,_⟩ := pair x y (vt _ hx) hy
    exact (cut.1 y (h.2.2.1 x (cut.2 x (all 0) hx) y (all 1) yd xy)).2
  · intro x y hx xd hy comp
    obtain_dep ⟨_,_,_,h,all,cut,_⟩ := pair x y hx hy
    exact (h.2.2.2 x (all 0) y (all 1) xd (fun t ht => ((comp t).mp ht).1)
      (fun t ht => (comp t).trans (and_iff_right ht))).imp (fun a => (cut.1 _ a).2) (fun a => (cut.1 _ a).2)

end Dj_bounded_map_d
end YesMetaZFC.SetTheory.InnerModel
