import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderDescent
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderTerms

/-! # 长扩张的序数判据与坐标的可数定向并

先把背景模型中给出的两列还原为同一载体上的项，反向用依赖选择和
K 内的秩函数。坐标集不必是序数；定向并必须容纳每一条内部 ω 列的
全部坐标。只容纳每个有限段并不足够。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ α β j F T : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (ck : Dj_core_d k ω κ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw ck

/-- 在单个传递 K 载体中收齐整列代表。只对内部项集施行极小元原理。 -/
theoremₛ Dj_long_wf_d.no_chain_l (wf : Dj_long_wf_d k ω κ j δ) (oa : M.IsOrdinal α) :
    ¬ Dj_long_chain_d k ω κ j δ α F T := by
  rintro ⟨tn,⟨L,fn⟩,rows,step⟩
  let a : D.Domain := ⟨α,dj_core_ordinal_l Z α oa⟩
  let v : D.Domain := ⟨κ,ck⟩
  obtainₛ P, pair := ⟪{a,v}⟫ via l
  obtain_dep ⟨A,tc⟩ := ZF.tc_exists_l J W P
  have tr := image_transitive_l (Subtype.val : D.Domain → M.Domain) (dj_core_inner_l Z ω).full tc.1
  have ka := tr P.val tc.2.1 κ ((pair v).mpr (.inr rfl))
  have aa := tr P.val tc.2.1 α ((pair a).mpr (.inl rfl))
  obtain_dep ⟨G,pool,_⟩ := dj_core_stock_l C hw ck A.property
  obtainₛ B, prod := ⟪G ×ₖ δ⟫
  obtainₛ R, _rel, edge := ⟪x,y ∈ B | Dj_ext_edge_d(κ,j,x,y)⟫ using I
  obtainₛ H, cut := ⟪x ∈ B | ∃ n ∈ ω, ∃ f ∈ L, ∃ ξ ∈ δ,
    rd_entry0_sat_l(n,f,F) ∧ rd_entry0_sat_l(n,ξ,T) ∧ kpair0_sat_l(x,f,ξ)⟫
  have term n (nw : M.mem n ω) : ∃ p f ξ, M.mem p H ∧
      Rd_entry_d n f F ∧ Rd_entry_d n ξ T ∧ KPair_d M p f ξ := by
    obtain_dep ⟨f,fl,nf⟩ := fn.2.1 n nw
    obtain_dep ⟨ξ,xd,nx⟩ := tn.2.1 n nw
    obtain_dep ⟨p,tag⟩ := I.total f ξ
    obtain ⟨cf,ff⟩ := rows n f nf
    have fg := (pool.read f).mpr ⟨ff.mono_target_l (tr α aa),cf⟩
    exact ⟨p,f,ξ,(cut p).mpr ⟨(prod p).mpr ⟨f,fg,ξ,xd,tag⟩,n,nw,f,fl,ξ,xd,nf,nx,tag⟩,nf,nx,tag⟩
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨p,_,_,ph,_⟩ := term o ow
  obtain_dep ⟨x,xh,least⟩ := wf A.property tr ka pool.read prod edge H
    (fun y yh => ((cut y).mp yh).1) ⟨p,ph⟩
  obtain_dep ⟨xb,n,nw,f,_,ξ,_,nf,nx,tag⟩ := (cut x).mp xh
  obtain_dep ⟨m,mn,mw⟩ := hw.1.2 n nw
  obtain_dep ⟨y,g,η,yh,mg,my,tag'⟩ := term m mw
  obtain_dep ⟨E,S,es,ex,low⟩ := step n m f g ξ η mn nf mg nx my
  exact least y yh ((edge y x).mpr
    ⟨((cut y).mp yh).1,xb,g,η,f,ξ,E,S,tag',tag,es,ex,low⟩)

/-- 可数链判据的反向用的是背景 ZFC 中的 DC。 -/
theoremₛ dj_long_wf_iff_l :
    Dj_long_wf_d k ω κ j δ ↔ ∀ α, M.IsOrdinal α → ¬ Dj_long_desc_d k ω κ j δ α := by
  constructor
  · rintro wf α oa ⟨_,_,chain⟩
    exact wf.no_chain_l C hw ck oa chain
  · intro none A G B R ca _ _ sp prod edge
    apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
    intro S seq drop
    obtain_dep ⟨α,oa,desc⟩ := dj_rank_descent_l C hw ck ca sp prod edge seq drop
    exact none α oa desc

/-- 任一内部可数坐标族能一并放入一份良基局部扩张，就给出整体良基性。 -/
theoremₛ dj_long_wf_directed_l
    (local' : ∀ T, Fn0_d ω δ T → ∃ β, Fn0_d ω β T ∧ Dj_long_wf_d k ω κ j β) :
    Dj_long_wf_d k ω κ j δ := by
  apply (dj_long_wf_iff_l C hw ck).mpr
  rintro α oa ⟨F,T,tn,rest⟩
  obtain_dep ⟨β,tb,wf⟩ := local' T tn
  exact wf.no_chain_l C hw ck (F := F) (T := T) oa ⟨tb,rest⟩

/-- 在内部不可数共尾的高度，可以沿任意共尾子系验证。 -/
theoremₛ dj_long_wf_limit_l (wide : Lr_wide_d ω δ)
    (cof : ∀ α, M.mem α δ → ∃ β, M.MemberSubset α β ∧ Dj_long_wf_d k ω κ j β) :
    Dj_long_wf_d k ω κ j δ := by
  apply dj_long_wf_directed_l C hw ck
  intro T tn
  obtain_dep ⟨α,ad,bound⟩ := wide T tn
  obtain_dep ⟨β,sub,wf⟩ := cof α ad
  exact ⟨β,(tn.retarget_l bound).mono_target_l sub,wf⟩

end YesMetaZFC.SetTheory.InnerModel
