import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLongBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderCompression
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderExhaust

/-! # 完整原像分支的最小长扩张障碍

后一个壳可沿任意指定的参数选取。两次扩张共用的下降链所接触的序数，
在 K 中没有序型更小的覆盖。不过整个最小界可在背景中分解成可数个 K 中的 κ 小集。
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

theoremₛ long_obstruction_l {R} (no : ¬ Im_measurable_d Z)
    (agree : Dj_agree_d k ω κ Q A) (extra : M.CardinalLessOrEqual I R μ) (Ψ : List Lr_formula) :
    ∃ (r : M.Domain) (b : K.Domain), M.IsRestrictionOf I r j E ∧ Dj_region_map_d k ω κ E δ F r ∧
      M.mem η b.val ∧ M.mem b.val δ ∧ K.IsCofinality J v b ∧ Dj_exhaust_d k ω κ b.val ∧
      (∀ u, M.mem u b.val → ¬ Dj_long_desc_d k ω κ r δ u) ∧
      ∃ ν ξ N p L D V G H f s W₀ T₀,
        Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ ∧
        Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧ (∀ y, M.mem y R → ∃ x, Rd_entry_d x y p) ∧
        M.mem b.val ν ∧ M.IsRestrictionOf I s f E ∧ M.mem W₀ N ∧ M.mem T₀ N ∧
        Dj_long_chain_d k ω κ r δ b.val W₀ T₀ ∧ Dj_long_chain_d k ω κ s ν b.val W₀ T₀ ∧
        ∀ D, Dj_core_d k ω D → M.MemberSubset D b.val → Dj_values_d W₀ D →
          ∃ h, Dj_core_d k ω h ∧ Or_subset_rank_d I D b.val h := by
  obtain_dep ⟨r,α,jr,m,oa,ea,desc,first⟩ := g.long_l C hw inf wm hd bad agree no
  let b : K.Domain := ⟨α,dj_core_ordinal_l Z α oa⟩
  have fix i (ik : M.mem i κ) :=
    (jr.2 i i).mpr ⟨g.sourceTrans κ g.critical i ik,g.fixed i ik⟩
  have cf := desc.cofinality_l C hw (d := v) (a := b) m fix oa first
  have cv := (g.toDj_lift_d.regular_l Z hw g.square agree).isCardinal
  have wk := g.limit.1.transitive μ g.lower ω wm
  have ex := desc.exhaust_l C hw (v := v) (a := b)
    ⟨cv,ZF.exists_inclusionInjection W J (cv.1.transitive _ wk)⟩ oa first
  obtain_dep ⟨ad,ν,ξ,N,p,L,D,V,G,H,f,s,W₀,T₀,h,q,hit,av,fs,wn,tn,low,mid⟩ :=
    g.long_bound_l C hw inf wm hd bad no extra jr oa desc first Ψ
  exact ⟨r,b,jr,m,ea,ad,cf,ex,first,ν,ξ,N,p,L,D,V,G,H,f,s,W₀,T₀,h,q,hit,av,fs,wn,tn,low,mid,
    fun _ cd sub values => low.order_l Z hw v.property cd values oa sub first⟩

end Dj_reduction_d

end YesMetaZFC.SetTheory.InnerModel
