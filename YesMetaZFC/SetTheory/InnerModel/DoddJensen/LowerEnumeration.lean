import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerModel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse

/-! # 用低部自身的良序恢复生成鼠模型

在低部里枚举含指定对象的传递集合。把枚举移到临界点高于其定义域的层，
然后取有限序数名字的生成壳。枚举保证坍塌固定整个传递集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_lower_model_l Z

/-- 一个低部中的枚举即可把整个值域放入同一个生成鼠模型。 -/
theorem dj_lower_enum_mouse_l {ω γ T f D X U : M.Domain} (hw : M.IsOmega ω)
    (it : Dj_iterable_d k D X U) (hf : Dj_lower_d k f) (og : M.IsOrdinal γ)
    (tr : M.TransitiveSet T) (bij : M.IsSetBijectionFromTo I f γ T) :
    ∃ d Y W, Dj_mouse1_d k ω d Y W ∧ M.mem γ d ∧ M.MemberSubset T Y := by
  obtain_dep ⟨a, A, L, V, ia, rank, fa, fv⟩ := (dj_lower_iff_l Z it).mp hf
  obtain_dep ⟨δ, B, P, _, _, gd, _, t, _, _⟩ := dj_compare_l Z og ia ia
  have fb := (t.low_rank_l Z (.inr rfl) rank f fv).mp fa
  have fn := fn0_of_function_l k bij.1.1
  apply (t.iterable_l Z ia).enumerated_mouse_l Z hw gd fb tr fn
  exact fun y => ⟨fun hy => (bij.2 y hy).imp fun _ h => h.2, fun ⟨_, ij⟩ => (fn.bound_l ij).2⟩

theorem dj_lower_full_l (a : N.Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : N.Domain, N.mem b a ∧ b.val = y :=
  ⟨fun h => ⟨⟨y, a.property.transitive_l Z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩

/-- 低部满足 ZFC 时，可在其中对传递闭包取一个序数枚举。 -/
theorem dj_lower_generated_l {ω x : M.Domain} (hw : M.IsOmega ω)
    (base : N.Models ZFC) (hx : Dj_lower_d k x) : Dj_constructible_d k ω x := by
  rcases hx with hl | ⟨D, X, U, V, it, rank, xx, xv⟩
  · exact .inl hl
  let a : N.Domain := ⟨x, .inr ⟨D, X, U, V, it, rank, xx, xv⟩⟩
  let z := ZFC.models_zf_l base
  let l := ZF.modelsKP z
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := dj_lower_full_l Z
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l (kp_pair_l l) z a
  obtain_dep ⟨γ, cg, f, bij⟩ := ZFC.cardinal_rep_l (kp_pair_l l) base T
  have og := (KP.kp_ord_image_l l k e ei full).mp cg.1
  have out := KP.kp_bijection_image_l l k e ei full bij
  have tr := (tc.image_l (ZF.models_kpi_l z) (ZF.models_kpi_l Z) e ei full).1
  obtain_dep ⟨d, Y, W, m, _, sub⟩ := dj_lower_enum_mouse_l Z hw it f.property og tr out
  obtain_dep ⟨s, code⟩ := pc_triple_exists_l k d Y W
  exact .inr ⟨s, ⟨d, Y, W, code, m⟩,
    (Dj_mouse_construct_d.coordinates_l Z code).2.1.transitive_l Z (sub x tc.2.1)⟩

end YesMetaZFC.SetTheory.InnerModel
