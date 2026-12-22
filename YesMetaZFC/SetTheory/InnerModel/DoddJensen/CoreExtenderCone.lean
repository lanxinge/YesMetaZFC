import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDescent

/-! # 把长扩张中一条边限制在上项命中的集合

在前一坐标的命中集上截取比较矩阵，再向新坐标投影。
若上一项至多为 β，下一项就严格小于 β。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ X Y j α β f g ξ η F T G P : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (a : Extensional M) in
set_predicate Dj_term_bound_d / dj_term_bound_m (j ξ f β) in M using a :=
  ⟪∃ P Q, rd_entry0_sat_l(P,Q,j) ∧ ξ ∈ Q ∧ ∀ i ∈ P, ∃ x ∈ β, rd_entry0_sat_l(i,x,f)⟫

variable (r : Dj_frame_d k κ X δ Y j) (xd : M.mem ξ δ) (yd : M.mem η δ)
  (fn : Fn0_d κ α f) (lt : Dj_term_lt_d κ j g η f ξ)
include r xd yd fn lt

theoremₛ Dj_term_lt_d.cut_l (hit : Dj_term_bound_d j ξ f β) :
    ∃ R S, Rd_entry_d R S j ∧ Rd_entry_d η ξ S ∧
      ∀ i, M.mem i κ → ∀ l, M.mem l κ → Rd_entry_d i l R →
        ∃ x y, Rd_entry_d i x g ∧ Rd_entry_d l y f ∧ M.mem x y ∧ M.mem y β := by
  obtain_dep ⟨A,B,ab,yx,less⟩ := lt
  obtain_dep ⟨P,Q,pq,xq,low⟩ := hit
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (p u z) ⟪∃ x ∈ u, ∃ y ∈ u, ⌜kpair0_m⌝ₚ(p, x, y) ∧ y ∈ z⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))) }
  let ρ (a b : M.Domain) := envₛ[a, b]
  have read a b p : φ.denote (ρ a b) p ↔
      ∃ i, M.mem i a ∧ ∃ l, M.mem l a ∧ KPair_d M p i l ∧ M.mem l b := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨R,S,rs,src,dst⟩ := r.separate_l Z ab φ (ρ κ P) (ρ δ Q) (by rowₛ [r.move, pq])
  obtain_dep ⟨p,tag,pb⟩ := yx
  refine ⟨R,S,rs,⟨p,tag,(dst p).mpr ⟨pb,(read δ Q p).mpr ⟨η,yd,ξ,xd,tag,xq⟩⟩⟩,?_⟩
  rintro i ik l lk ⟨q,pair,qr⟩
  obtain ⟨qa,good⟩ := (src q).mp qr
  obtain_dep ⟨_,_,_,_,tag',lp⟩ := (read κ P q).mp good
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag'
  obtain_dep ⟨x,y,ix,ly,xy⟩ := less i ik l lk ⟨q,pair,qa⟩
  obtain_dep ⟨z,zb,lz⟩ := low l lp
  chaseₛ

theoremₛ Dj_term_lt_d.down_l (hit) {b} (below : ∀ y, M.mem y β → M.MemberSubset y b) :
    Dj_term_bound_d j η g b := by
  obtain_dep ⟨R,S,rs,yx,small⟩ := fillₛ lt.cut_l via []
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (x z R) ⟪∃ y ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ (a c : M.Domain) := envₛ[a, c]
  have read a c i : φ.denote (ρ a c) i ↔ ∃ l, M.mem l a ∧ Rd_entry_d i l c := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨P,Q,pq,src,dst⟩ := r.separate_l Z r.move φ (ρ κ R) (ρ δ S) (by rowₛ [r.move, rs])
  refine ⟨P,Q,pq,(dst η).mpr ⟨yd,(read δ S η).mpr ⟨ξ,xd,yx⟩⟩,fun i ip => ?_⟩
  obtain ⟨ik,h⟩ := (src i).mp ip
  obtain_dep ⟨l,lk,il⟩ := (read κ R i).mp h
  obtain_dep ⟨x,y,ix,_,xy,yb⟩ := small i ik l lk il
  balance via []

end YesMetaZFC.SetTheory.InnerModel
