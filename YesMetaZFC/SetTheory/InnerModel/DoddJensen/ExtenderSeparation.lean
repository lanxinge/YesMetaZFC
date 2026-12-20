import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderDifference

/-! # 不同的项由同族中的一个成员区分
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {θ ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只要求沿实际使用的投影能重标代表。 -/
def Dj_relabel_d (κ A G p : M.Domain) : Prop :=
  ∀ f, M.mem f G → ∃ g, M.mem g G ∧ Cp0_d κ κ A p f g

def Dj_joint_d (κ δ j A G : M.Domain) : Prop :=
  ∀ ⦃ξ η⦄, M.mem ξ δ → M.mem η δ → ∃ ζ p q, M.mem ζ δ ∧
    Dj_proj_d κ j ζ ξ p ∧ Dj_proj_d κ j ζ η q ∧ Dj_relabel_d κ A G p ∧ Dj_relabel_d κ A G q

namespace Dj_ext_d
variable (s : Dj_ext_d k κ X θ δ Y j A G)
include s

variable {x y : Dj_term_m G δ} {ξ p q h f g : M.Domain}

/-- 在共同坐标上，二元判定与逐点取值的真值在一个命中集上一致。 -/
theoremₛ truth_l {P} (xd : M.mem ξ δ)
    (xp : Dj_proj_d κ j ξ x.pt p) (yq : Dj_proj_d κ j ξ y.pt q)
    (mat : Dj_matrix_in_d κ X (Dj_apply_d x.fn y.fn P))
    (left : Cp0_d κ κ A p x.fn f) (right : Cp0_d κ κ A q y.fn g) :
    Dj_at_seed_d j ξ (fun i => ∀ u v, Rd_entry_d i u f → Rd_entry_d i v g → (P u v ↔ x.test y κ j P)) := by
  have fx := s.functions _ x.member
  have gy := s.functions _ y.member
  have test {i a b u v} (ia : Rd_entry_d i a p) (ib : Rd_entry_d i b q)
      (iu : Rd_entry_d i u f) (iv : Rd_entry_d i v g) : Dj_apply_d x.fn y.fn P a b ↔ P u v :=
    dj_apply_iff_l fx gy ((left.value_l xp.1 fx ia).mp iu) ((right.value_l yq.1 gy ib).mp iv) P
  by_cases hit : x.test y κ j P
  · refine (s.pull_two_l Z (s.sub _ xd) xp yq hit).mono_l ?_
    rintro i ⟨a, b, ia, ib, ok⟩ u v iu iv
    exact iff_of_true ((test ia ib iu iv).mp ok) hit
  · have neg := (s.decide_l Z (s.sub _ x.index) (s.sub _ y.index) mat).resolve_left hit
    refine (s.pull_two_l Z (s.sub _ xd) xp yq neg).mono_l ?_
    rintro i ⟨a, b, ia, ib, no⟩ u v iu iv
    exact iff_of_false (fun ok => no ((test ia ib iu iv).mpr ok)) hit

theoremₛ reduce_l (proj : Dj_projectable_d κ X A G) (xp) :
    ∃ f, M.mem f G ∧ Cp0_d κ κ A p x.fn f := by
  obtain_dep ⟨fp, _, pp, _⟩ := xp
  exact proj p x.fn (s.inject.1.input_mem_of_pairMember pp) fp x.member

theoremₛ joint_project_l (proj : Dj_projectable_d κ X A G) : Dj_joint_d κ δ j A G := by
  intro a b ad bd
  obtain_dep ⟨u,p,q,ud,ap,bq⟩ := s.joint ad bd
  have lift {p t} (h : Dj_proj_d κ j u t p) : Dj_relabel_d κ A G p := by
    obtain_dep ⟨fp,_,pp,_⟩ := h
    exact fun f => proj p f (s.inject.1.input_mem_of_pairMember pp) fp
  exact ⟨u,p,q,ud,ap,bq,lift ap,lift bq⟩

theoremₛ ext_l (joint : Dj_joint_d κ δ j A G) (dist : Dj_distinguish_d G)
    (same : ∀ z : Dj_term_m G δ, z.test x κ j M.mem ↔ z.test y κ j M.mem) : x.test y κ j Eq := by
  obtain_dep ⟨ξ,p,q,xd,xp,yq,left,right⟩ := joint x.index y.index
  obtain_dep ⟨f,fg,cf⟩ := left x.fn x.member
  obtain_dep ⟨g,gg,cg⟩ := right y.fn y.member
  obtain_dep ⟨r, rg, witness⟩ := dist f g fg gg
  let z : Dj_term_m G δ := ⟨r, ξ, rg, xd⟩
  obtain_dep ⟨l, zl, id⟩ := s.identity_l Z (s.sub _ xd)
  have cr : Cp0_d κ κ A l r r := by
    have fr := s.functions _ rg
    refine ⟨fr, fun i ik => ?_⟩
    obtain_dep ⟨u, ua, iu⟩ := fr.2.1 i ik
    exact ⟨i, ik, u, ua, id i ik, iu, iu⟩
  have tx := s.truth_l Z (x := z) (y := x) xd zl xp (s.member _ _ rg x.member) cr cf
  have ty := s.truth_l Z (x := z) (y := y) xd zl yq (s.member _ _ rg y.member) cr cg
  have eq := s.truth_l Z (x := x) (y := y) xd xp yq (s.equal _ _ x.member y.member) cf cg
  obtain_dep ⟨i, ik, ⟨ix, iy⟩, test⟩ := s.realize_l Z (s.principal_l Z (s.sub _ xd)) (s.inter_l Z (s.inter_l Z tx ty) eq)
  obtain_dep ⟨u, _, iu⟩ := cf.1.2.1 i ik
  obtain_dep ⟨v, _, iv⟩ := cg.1.2.1 i ik
  obtain_dep ⟨w, _, iw⟩ := cr.1.2.1 i ik
  exact (test u v iu iv).mp (witness i u v w iu iv iw
    ((ix w u iw iu).trans ((same z).trans (iy w v iw iv).symm)))

end Dj_ext_d

end YesMetaZFC.SetTheory.InnerModel
