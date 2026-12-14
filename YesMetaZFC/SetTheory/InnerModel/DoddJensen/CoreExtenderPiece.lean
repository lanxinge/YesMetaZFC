import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderSource
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDiagram

/-! # 按一段坐标扩张任意传递的 K 集合

统一使用原片段上的关系表计算隶属。图中保留全部代表与坍塌，
常值图的方程和有界初等性由这些数据推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

structure Dj_support_d (p : M.Models KP) (ω κ X θ Y j δ : M.Domain) : Prop extends
    Dj_region_map_d p ω κ X θ Y j where
  part : M.MemberSubset δ θ
  nonempty : ∃ ξ, M.mem ξ δ
  directed : Dj_directed_d κ δ j

variable (p : M.Models KP) in
set_predicate Dj_reps_d / dj_reps_m (ω κ A G) in M using p, p.1 :=
  ⟪∀ f, f ∈ G ↔ Fn0_d(κ,A,f) ∧ Dj_core_d(ω,f)⟫

variable (p : M.Models KP) in
set_predicate Dj_long_piece_d / dj_long_piece_m (ω κ j δ A T m) in M using p, p.1, (kp_pair_l p) :=
  ⟪Dj_core_d(ω,A) ∧ Formula.satisfies_isTransitive_iff(A) ∧ κ ∈ A ∧
    ∃ G F, Dj_reps_d(ω,κ,A,G) ∧ Dj_ext_raw_d(κ,δ,j,G,T,F) ∧ Dj_principal_d(κ,δ,A,G,T,F,m)⟫

variable {m : M.Domain}
namespace Dj_support_d
variable (s : Dj_support_d k ω κ X θ Y j δ)
include s

omit hw in
theoremₛ index_l : Dj_core_d k ω κ := s.core.transitive_l Z (s.inject.1.input_mem_of_pairMember s.move)

theoremₛ stock_l (sp : Dj_reps_d k ω κ A G) : Dj_stock_d κ A G (Dj_core_d k ω) :=
  ⟨⟨s.index_l C,fun _ cx => cx.sep_l Z hw,fun _ cy => (s.index_l C).uniform_l C hw cy⟩,sp⟩

theoremₛ real_l (ca : Dj_core_d k ω A) (ta : M.TransitiveSet A) (ka : M.mem κ A)
    (sp) (raw : Dj_ext_raw_d k κ δ j G T F) : Dj_real_d k κ X θ δ Y j A G T F := by
  have pool := s.stock_l C hw sp
  have ck := s.index_l C
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have ext := pool.extender_l Z s.toDj_frame_d s.part s.nonempty s.directed sq
    (ck.product_l Z hw ck sq) (fun R rq cr => s.agree_l C sq R cr (.inr rq)) ca (fun _ h => h)
  exact ⟨ext,pool.reindex_l Z ca (fun _ h => h) (fun _ px _ => s.core.transitive_l Z px),
    pool.distinguish_l C ca ta ka,raw⟩

theoremₛ piece_l (ca ta ka sp raw) : ∃ m, Dj_long_piece_d k ω κ j δ A T m := by
  have real := s.real_l C hw ca ta ka sp raw
  obtain_dep ⟨m,main⟩ := real.principal_map_l Z (fun _ xa => (s.stock_l C hw sp).constant_l Z ca
    (fun _ h => h) (ca.transitive_l Z xa) xa)
  exact ⟨m,ca,ta,ka,G,F,sp,raw,main⟩

theoremₛ bounded_l (p : Dj_long_piece_d k ω κ j δ A T m) : Dj_bounded_map_d A T m := by
  obtain_dep ⟨ca,ta,ka,G,F,sp,raw,main⟩ := p
  have r := s.real_l C hw ca ta ka sp raw
  have choice := (s.stock_l C hw sp).choice_l C ca ta ka
    (fun _ cx xk => s.subsets (s.inject.1.input_mem_of_pairMember s.move) cx xk)
  exact ⟨ta,r.trans_l Z,main.1,r.principal_delta_l Z main choice⟩

end Dj_support_d

end YesMetaZFC.SetTheory.InnerModel
