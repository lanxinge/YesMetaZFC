import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPointBound

/-! # 任意完整原像都能扩张到遗漏关系的壳

若每次扩张仍然完整，就为 δ 的每个成员选一个更高的编号初段，并把
临界点与支撑界一起界住。再让新壳捕获这张界函数，新临界点必为闭点。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f R : M.Domain}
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
variable (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I R μ)
include hw inf wm hd bad g no extra

theoremₛ Dj_reduction_d.extend_missing_l (agree : Dj_agree_d k ω κ Q A) (Ψ : List Lr_formula) :
    ∃ ν ξ N p L D V G H f,
      Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ ∧
      (M.IsRegularCardinal I μ → Dj_prepared_d k ω μ N p) ∧
      Dj_transition_d k ω κ ν η ξ B j N p S G E H U f ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y p) ∧ (∀ y, M.mem y R → ∃ x, Rd_entry_d x y p) ∧
      ¬ Dj_agree_d k ω ν D L := by
  apply Classical.byContradiction
  intro none
  obtain_dep ⟨_,next,_,hf⟩ := g.full_l C hw hd.1 bad.ordinal agree
  obtain_dep ⟨m,num⟩ := bad.region_size_l C hw inf hd no next hf
  obtainₛ B₀,put := ⟪R ∪ {m}⟫
  have small := ZF.infinite_insert_l I Z hw inf extra put
  have choose z : ∃ ν ξ N p L D V G H u w,
      Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ ∧
        Dj_agree_d k ω ν D L ∧ Rd_entry_d u m p ∧ Rd_entry_d w z p := by
    obtainₛ B₁,add := ⟪B₀ ∪ {z}⟫
    obtain_dep ⟨ν,ξ,N,p,L,D,V,G,H,f,h,prep,q,cover,hit⟩ :=
      g.extend_l C hw inf wm hd bad no (ZF.infinite_insert_l I Z hw inf small add) Ψ
    have base y hy := hit y ((add y).mpr (.inl hy))
    obtain_dep ⟨u,um⟩ := base m ((put m).mpr (.inr rfl))
    obtain_dep ⟨w,wz⟩ := hit z ((add z).mpr (.inr rfl))
    exact ⟨ν,ξ,N,p,L,D,V,G,H,u,w,h,Classical.byContradiction fun miss =>
      none ⟨ν,ξ,N,p,L,D,V,G,H,f,h,prep,q,cover,fun y hy => base y ((put y).mpr (.inl hy)),miss⟩,um,wz⟩
  let φ : BinarySchema 5 := ⟨closedₛ dj_point_above_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,δ,F,P,m].get i,fun _ => ω⟩
  have sat i b : φ.denote ρ i b ↔ Dj_point_above_d k ω δ F P m i b := readₛ dj_point_above_sat_l k ..
  obtain_dep ⟨p,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := δ) (Y := δ) (by
    intro i id'
    obtain_dep ⟨ν,_,_,_,_,_,_,_,_,_,w,h,a,um,wi⟩ := choose i
    have o := h.toLr_map_d
    have wv := (o.mem_l Z hw wi h.move).mpr id'
    have iv : M.mem i ν := o.unique_l (h.fixed w wv) wi ▸ wv
    obtain_dep ⟨b,bd,good⟩ := h.point_l C hw inf wm hd bad a num um iv
    exact ⟨b,bd,(sat i b).mpr good⟩)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,h,a,um,wp⟩ := choose p
  apply h.not_closed_l C hw inf wm hd bad a num um no
  intro i iv
  obtain_dep ⟨b,bv,ib⟩ := h.toDj_lift_d.closed_l Z hw wp (fn0_of_function_l k fn) iv
  exact ⟨b,bv,(sat i b).mp (pick i b ib)⟩

omit g in
/-- 可直接从最小覆盖反例选取不完整的原像，仍允许指定任意 μ 小的参数集。 -/
theoremₛ Dj_failure_d.missing_hull_l (Φ : List Lr_formula) :
    ∃ κ η B j A Q U S P E F, Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ ∧
      (M.IsRegularCardinal I μ → Dj_prepared_d k ω μ B j) ∧
      (∀ y, M.mem y X → ∃ x, Rd_entry_d x y j) ∧ (∀ y, M.mem y R → ∃ x, Rd_entry_d x y j) ∧
      ¬ Dj_agree_d k ω κ Q A := by
  obtain_dep ⟨κ,η,B,j,A,Q,U,S,P,E,F,h,prep,cover,hit⟩ := bad.reduce_l C hw inf wm hd no extra Φ
  by_cases agree : Dj_agree_d k ω κ Q A
  case neg => exact ⟨κ,η,B,j,A,Q,U,S,P,E,F,h,prep,cover,hit,agree⟩
  obtain_dep ⟨ν,ξ,N,p,L,D,V,G,H,_,q,ready,_,cov,res,miss⟩ :=
    h.extend_missing_l C hw inf wm hd bad no extra agree Φ
  exact ⟨ν,ξ,N,p,L,D,V,G,P,H,F,q,ready,cov,res,miss⟩

end YesMetaZFC.SetTheory.InnerModel
