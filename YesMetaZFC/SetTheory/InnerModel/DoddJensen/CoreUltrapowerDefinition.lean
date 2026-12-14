import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerInclusion

/-! # 类超幂和常值图的一阶定义

用一张实际商图和坍塌图见证局部取值，使背景中的分离和反射
能直接用于这张类图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ V X Y j x y : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_piece0_d / dj_piece0_m (ω κ V X Y j) in M using k, k.1, (kp_pair_l k) :=
  ⟪Dj_core_d(ω,X) ∧ Formula.satisfies_isTransitive_iff(X) ∧ Formula.satisfies_isTransitive_iff(Y) ∧
    (∃ c R d S, smem_sat_l(c,X,R) ∧ smem_sat_l(d,Y,S) ∧ smap_sat_l(ω,c,d,X,Y,j)) ∧
    ∃ c R q G u B T F, smem_sat_l(c,X,R) ∧
      ((∀ f, f ∈ G ↔ Dj_core_d(ω,f) ∧ Fn0_d(κ,X,f)) ∧ rp_model_sat_l(κ,X,V,R,q,G,u,B,T)) ∧
      wc_iso_sat_l(B,T,Y,F) ∧ ∀ x y, rd_entry0_sat_l(x,y,j) ↔ x ∈ X ∧ Dj_real_const_d(κ,u,F,x,y)⟫

theoremₛ dj_piece_iff_l (k : M.Models KP) : Dj_piece0_d k ω κ V X Y j ↔ Dj_piece_d k ω κ V X Y j :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.trans, h.2.2.elementary, h.2.2.data⟩⟩

variable (k : M.Models KP) in
set_predicate Dj_jump0_d / dj_jump_m (ω κ V x y) in M using k, k.1 :=
  ⟪∃ X Y j, Dj_piece0_d(ω,κ,V,X,Y,j) ∧ rd_entry0_sat_l(x,y,j)⟫

theoremₛ dj_jump_iff_l (k) : Dj_jump0_d k ω κ V x y ↔ Dj_jump_d k ω κ V x y :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr (dj_piece_iff_l k) Iff.rfl

end YesMetaZFC.SetTheory.InnerModel
