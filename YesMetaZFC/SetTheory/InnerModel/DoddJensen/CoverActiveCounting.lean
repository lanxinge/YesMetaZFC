import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveBound

/-! # 用截断图与目标坐标计数

两个代表若取值都低于 j*(c)，且在同一目标坐标使用同一张截断图，
则在一张命中的低表上相等。故 j*(c) 的前驱只需早期阶段中的函数图
及原坐标来编号，函数的其余部分和高等级参数都不参与计数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {R η L a W N j Ξ c b p q y z : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_clip_name_d / dj_clip_name_m (q y η W Ξ j F B c) bound in M using e :=
  ⟪∃ p ξ, kpair0_sat_l(q,p,ξ) ∧ ∃ v ∈ η, Formula.satisfies_isLimitOrdinal_iff(v) ∧
    ∃ δ, rd_entry0_sat_l(v,δ,j) ∧ ξ ∈ δ ∧ ∃ f ∈ Ξ, Fn0_d(v,W,f) ∧ Dj_clip_d(v,c,f,p) ∧
      Dj_output_d(F,B,f,ξ,y)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable {t : Dj_collapse_m k R η L a W N j Ξ} {s : Dj_site_m t}

theoremₛ Dj_val_m.below_l (x : Dj_val_m s) (cb : Rd_entry_d c b t.g) (xb : M.mem x.val b) :
    x.on_d fun u => M.mem u c :=
  (t.at_constant_l Z x cb).mono_l fun _ ok u iu => (ok u iu).mpr xb

theoremₛ Dj_val_m.clip_eq_l (x y : Dj_val_m s) (cb : Rd_entry_d c b t.g)
    (xb : M.mem x.val b) (yb : M.mem y.val b)
    (left : Dj_clip_d s.v c x.fn p) (right : Dj_clip_d s.v c y.fn p) : x.val = y.val := by
  have both := s.win.inter_l Z (x.below_l Z cb xb) (y.below_l Z cb yb)
  have same := s.win.inter_l Z both (x.eq_l Z y)
  obtain_dep ⟨i,iv,hit,eq⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) same
  obtain_dep ⟨u,_,iu⟩ := x.row_l iv
  obtain_dep ⟨w,_,iw⟩ := y.row_l iv
  exact (eq u w iu iw).mp ((fn0_function_l k left.1).1.2 i u w
    (left.2 i iv u (hit.1 u iu) iu) (right.2 i iv w (hit.2 w iw) iw))

private theoremₛ dj_clip_name_unique_l (t : Dj_collapse_m k R η L a W N j Ξ)
    (cb : Rd_entry_d c b t.g) (yb : M.mem y b) (zb : M.mem z b)
    (l : Dj_clip_name_d q y η W Ξ j t.F t.B c) (r : Dj_clip_name_d q z η W Ξ j t.F t.B c) : y = z := by
  obtain_dep ⟨p,ξ,pair,v,ve,lv,δ,vd,xd,f,fa,fn,fp,fy⟩ := l
  obtain_dep ⟨_,_,pair',u,_,_,_,_,_,g,ga,gn,gp,gz⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  obtain rfl := fp.1.domain_eq_l Z.1 gp.1
  obtain_dep ⟨e,D,w⟩ := t.family.window ve lv
  obtain rfl := t.family.inject.1.1.2 _ _ _ w.move vd
  let s : Dj_site_m t := ⟨v,_,D,ξ,ve,lv,w,xd⟩
  let a : Dj_val_m s := ⟨f,y,(w.pool f).mpr ⟨fn,fa⟩,fy⟩
  let b : Dj_val_m s := ⟨g,z,(w.pool g).mpr ⟨gn,ga⟩,gz⟩
  exact a.clip_eq_l Z b cb yb zb fp gp

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_collapse_m.count_l {A τ Q} (t : Dj_collapse_m k R η L a W N j Ξ)
    (cb : Rd_entry_d c b t.g) (prod : M.IsCartesianProduct I Q A τ)
    (coords : ∀ ⦃v e⦄, M.mem v η → Rd_entry_d v e j → M.MemberSubset e τ)
    (clip : ∀ ⦃v f⦄, M.mem v η → M.mem f Ξ → Fn0_d v W f → ∃ p, M.mem p A ∧ Dj_clip_d v c f p) :
    M.CardinalLessOrEqual I b Q := by
  let φ : BinarySchema 7 := ⟨closedₛ dj_clip_name_m⟩
  let ρ : Env M 7 := ⟨fun i => [η,W,Ξ,j,t.F,t.B,c].get i,fun _ => c⟩
  have sat y q : φ.denote ρ y q ↔ Dj_clip_name_d q y η W Ξ j t.F t.B c := readₛ dj_clip_name_sat_l Z.1 _
  obtain_dep ⟨f,fn,val⟩ := ZFC.uniformize_formula_l I C φ ρ (X := b) (Y := Q) (by
    intro y yb
    obtain_dep ⟨s,g,gw,out⟩ := t.onto_l Z (t.iso.transitive b (t.map.inject.1.output_mem_of_pairMember cb) y yb)
    obtain ⟨gn,ga⟩ := (s.win.pool g).mp gw
    obtain_dep ⟨p,pa,pg⟩ := clip s.low ga gn
    obtain_dep ⟨q,pair⟩ := I.total p s.ξ
    exact ⟨q,(prod q).mpr ⟨p,pa,s.ξ,coords s.low s.win.move s.ξ s.coord,pair⟩,
      (sat y q).mpr ⟨p,s.ξ,pair,s.v,s.low,s.limit,s.δ,s.win.move,s.coord,g,ga,gn,pg,out⟩⟩)
  refine ⟨f,fn,?_⟩
  intro x y q xq yq
  exact dj_clip_name_unique_l Z t cb (fn.input_mem_of_pairMember xq) (fn.input_mem_of_pairMember yq)
    ((sat x q).mp (val x q xq)) ((sat y q).mp (val y q yq))

end YesMetaZFC.SetTheory.InnerModel
