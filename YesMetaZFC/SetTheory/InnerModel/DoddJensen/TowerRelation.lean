import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTower

/-! # 扩张序列上二元关系的逐层搬运与共同坐标真值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (e : Extensional M)

set_predicate Dj_transport_d / dj_transport_m (p R S) in M using e :=
  ⟪∀ x y u v, rd_entry0_sat_l(x,u,p) → rd_entry0_sat_l(y,v,p) →
    (rd_entry0_sat_l(x,y,R) ↔ rd_entry0_sat_l(u,v,S))⟫

/-- 在共同坐标上，旧关系的逐点真值在一个命中集上等于新关系的真值。 -/
set_predicate Dj_law_d / dj_law_m (δ j G F R S) in M using e :=
  ⟪∀ ξ ∈ δ, ∀ f ∈ G, ∀ g ∈ G, ∀ u v, Dj_realize_d(F,f,ξ,u) → Dj_realize_d(F,g,ξ,v) →
    ∃ A B, rd_entry0_sat_l(A,B,j) ∧ ξ ∈ B ∧ ∀ i ∈ A, ∀ x y, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(i,y,g) →
      (rd_entry0_sat_l(x,y,R) ↔ rd_entry0_sat_l(u,v,S))⟫

set_predicate Dj_slot_d / dj_slot_m (i R B) in M using e :=
  ⟪rd_entry0_sat_l(i,R,B) ∧ ∀ S, rd_entry0_sat_l(i,S,B) → Formula.satisfies_extensionalEq_iff_eq(S,R)⟫
end

section
variable (l : M.Models KP)

/-- 只要求从某一内部有限时刻起持续相容。每一步存在量词会将起点向后移动一次。 -/
set_predicate Dj_good_d / dj_good_m (ω δ j H R) in M using l, l.1 :=
  ⟪∃ n ∈ ω, ∃ B, ∀ i ∈ ω, i ∉ n → ∀ D W p A G F m, Dj_record_d(H,i,D,W,p,A,G,F,m) →
    ∃ S, Dj_slot_d(i,S,B) ∧ Dj_core_d(ω,S) ∧ Dj_transport_d(p,R,S) ∧
      ∀ h ∈ ω, Formula.satisfies_isSuccessor_iff(h,i) → ∀ T, rd_entry0_sat_l(h,T,B) → Dj_law_d(δ,j,G,F,S,T)⟫
end

structure Dj_batch_d (k : M.Models KP) (ω δ j H R n B : M.Domain) : Prop where
  start : M.mem n ω
  row : ∀ a : Dj_node_m ω H, ¬ M.mem a.i n → ∃ S, Dj_slot_d a.i S B ∧ Dj_core_d k ω S ∧
    Dj_transport_d a.p R S ∧ ∀ h, M.mem h ω → M.SuccessorOf h a.i → ∀ T, Rd_entry_d h T B →
      Dj_law_d δ j a.G a.F S T

theoremₛ dj_good_iff_l {R} :
    Dj_good_d k ω δ j H R ↔ ∃ n B, Dj_batch_d k ω δ j H R n B := by
  constructor
  · rintro ⟨n, nw, B, h⟩
    exact ⟨n, B, nw, fun a hn => h a.i a.iw hn _ _ _ _ _ _ _ a.code⟩
  · rintro ⟨n, B, h⟩
    exact ⟨n, h.start, B, fun i iw hn D W p A G F m code =>
      h.row ⟨i, iw, D, W, p, A, G, F, m, code⟩ hn⟩

/-- 外部谓词只在原层上取值。关系本身及其整列解释都由模型内的集合见证。 -/
def Dj_rel_d (k : M.Models KP) (ω L δ j H : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∃ R, Dj_good_d k ω δ j H R ∧ ∀ x, M.mem x L → ∀ y, M.mem y L → (Rd_entry_d x y R ↔ P x y)

theoremₛ Dj_slot_d.eq_l {i S T B : M.Domain} (s : Dj_slot_d i S B) (t : Dj_slot_d i T B) : S = T := t.2 S s.1

theoremₛ Dj_law_d.at_l {G F R S ξ f g u v} (law : Dj_law_d δ j G F R S)
    (xd : M.mem ξ δ) (fg : M.mem f G) (gg : M.mem g G) (fu : Dj_realize_d F f ξ u) (gv : Dj_realize_d F g ξ v) :
    Dj_at_seed_d j ξ (fun i => ∀ x y, Rd_entry_d i x f → Rd_entry_d i y g → (Rd_entry_d x y R ↔ Rd_entry_d u v S)) :=
  law ξ xd f fg g gg u v fu gv

variable (t : Dj_tower_d k ω κ L U δ V j X Y H)
include t

namespace Dj_tower_d

theoremₛ present_l (a : Dj_node_m ω H) : Dj_present_d k ω κ L U δ a.D a.W a.p a.A :=
  (t.log.left_l Z a).1

theoremₛ pool_l (a) : Dj_pool_d k ω κ a.A a.G := (t.log.left_l Z a).2

theoremₛ base_l (a) : Dj_base_d k κ L U δ a.D a.W a.p :=
  ((t.present_l Z a).base_l Z).1

theoremₛ choice_l (a) : Dj_choice_d κ X a.G :=
  (t.present_l Z a).choice_l Z t.omega t.limit.1 (t.pool_l Z a) t.power

theoremₛ forward_l (a b : Dj_node_m ω H) (ab : M.SuccessorOf b.i a.i) {x u v}
    (xu : Rd_entry_d x u a.p) (xv : Rd_entry_d x v b.p) : Rd_entry_d u v a.m := by
  have h := t.step a b ab
  have ua := ((t.present_l Z a).2.2.2.2.2.2.2.2.2 u).mpr ⟨x, xu⟩
  obtain_dep ⟨w, _, uw⟩ := h.main.1.2.1 u ua
  exact ((t.base_l Z b).inject_l Z).1.1.2 x w v (h.comp x u w xu uw) xv ▸ uw

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel
