import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapower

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

theoremₛ dj_jump_iff_l (k) : Dj_jump0_d k ω κ V x y ↔ Dj_jump_d (Dj_piece_d k ω κ V) x y :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr (dj_piece_iff_l k) Iff.rfl

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_core_ultra_d.diagram_l (hw : M.IsOmega ω) (u : Dj_core_ultra_d k ω κ V) :
    Dj_diagram_d k ω (Dj_piece_d k ω κ V) := by
  refine ⟨fun _ _ _ h => h.1,?_,?_,fun _ _ _ _ _ _ p q sub => (u.extend_l C hw p q sub).2,
    fun _ _ _ _ _ _ => u.value_l C hw,?_⟩
  · intro X Y j part
    obtain_dep ⟨_,_,_,_,src,dst,map⟩ := part.2.2.elementary
    refine ⟨part.2.1,part.2.2.trans,fn0_of_function_l k map.1.1,?_⟩
    intro _ φ d c
    exact smap_delta_l I Z hw part.2.1 part.2.2.trans src dst map φ c d
  · intro x cx
    obtain_dep ⟨X,Y,j,part,_,xx⟩ := u.cover_l C hw cx
    exact ⟨X,Y,j,part,xx⟩
  · let φ : BinarySchema 3 := ⟨closedₛ dj_jump_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
    let ρ : Env M 3 := ⟨Fin.cases ω (Fin.cases κ (fun _ => V)),fun _ => ω⟩
    exact ⟨3,φ,ρ,fun x y =>
      (show φ.denote ρ x y ↔ Dj_jump0_d k ω κ V x y from readₛ dj_jump_sat_l k ..).trans (dj_jump_iff_l k)⟩

end YesMetaZFC.SetTheory.InnerModel
