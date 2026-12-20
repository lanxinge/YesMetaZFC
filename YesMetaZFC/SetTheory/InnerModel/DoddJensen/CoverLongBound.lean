import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLongReflect

/-! # 最早非良基界在两张图的临界点之间

第二个壳可以同时保留任意指定的小集。两列都属于这个壳；沿任一张图
检验时使用相同的函数列和相同的坐标列。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f α β r s T W₀ T₀ W₁ : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
local_alias "v" => (⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η,dj_core_ordinal_l Z η g.height⟩ : K.Domain)

namespace Dj_reduction_d
include hw inf wm hd bad g

theoremₛ long_bound_l {R} (no : ¬ Im_measurable_d Z)
    (extra : M.CardinalLessOrEqual I R μ)
    (jr : M.IsRestrictionOf I r j E) (oa : M.IsOrdinal α)
    (desc : Dj_long_desc_d k ω κ r δ α) (first : ∀ b, M.mem b α → ¬ Dj_long_desc_d k ω κ r δ b)
    (Ψ : List Lr_formula) :
    M.mem α δ ∧ ∃ ν ξ N p L D V G H f s W₀ T₀,
      Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ ∧
      Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧ (∀ y, M.mem y R → ∃ x, Rd_entry_d x y p) ∧
      M.mem α ν ∧ M.IsRestrictionOf I s f E ∧ M.mem W₀ N ∧ M.mem T₀ N ∧
      Dj_long_chain_d k ω κ r δ α W₀ T₀ ∧ Dj_long_chain_d k ω κ s ν α W₀ T₀ := by
  obtain_dep ⟨W₁,T,chain⟩ := desc
  obtain_dep ⟨B',fn⟩ := chain.2.1
  obtainₛ R₁, a₁ := ⟪R ∪ {α}⟫
  obtainₛ R₂, a₂ := ⟪R₁ ∪ {W₁}⟫
  obtainₛ R₃, a₃ := ⟪R₂ ∪ {T}⟫
  obtainₛ R₄, a₄ := ⟪R₃ ∪ {B'}⟫
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra a₁) a₂) a₃) a₄
  obtain_dep ⟨ν,ξ,N,p,L,D,V,G,H,f,h,_,q,_,hit⟩ := g.extend_l C hw inf wm hd bad no size Ψ
  have keep₃ y hy := hit y ((a₄ y).mpr (.inl hy))
  have keep₂ y hy := keep₃ y ((a₃ y).mpr (.inl hy))
  have keep₁ y hy := keep₂ y ((a₂ y).mpr (.inl hy))
  obtain_dep ⟨R',rr⟩ := hit B' ((a₄ B').mpr (.inr rfl))
  obtain_dep ⟨T₀,tt⟩ := keep₃ T ((a₃ T).mpr (.inr rfl))
  obtain_dep ⟨W₀,ww⟩ := keep₂ W₁ ((a₂ W₁).mpr (.inr rfl))
  obtain_dep ⟨b,ba⟩ := keep₁ α ((a₁ α).mpr (.inr rfl))
  obtainₛ s, fs := ⟪f ↾ E⟫ using I
  obtain ⟨low,mid⟩ := q.pull_chain_l C hw hd bad g h jr fs ww tt rr ba fn chain
  have m := h.toLr_map_d
  have eq := (dj_ordinal_preimage_l Z hw m ba oa).resolve_right
    (fun lt => first b lt ⟨W₀,T₀,low⟩)
  subst b
  obtainₛ _, inc := ⟪α ↪ N⟫ using I via (m.trans α (m.src_l ba))
  obtain_dep ⟨_,num⟩ := h.size
  have ad := (hd.2 α oa).mpr (ZF.exists_compositionInjection Z I inc num)
  exact ⟨ad,ν,ξ,N,p,L,D,V,G,H,f,s,W₀,T₀,h,q,fun y hy => keep₁ y ((a₁ y).mpr (.inl hy)),
    (m.mem_l Z hw ba h.move).mpr ad,fs,m.src_l ww,m.src_l tt,low,mid⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
