import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Pullback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Placement

/-! # 任意内部有限支撑上的相对超滤
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e S d f P x a b r A V n t h H q p u v w α : M.Domain}
variable {m B J L s T U W K ℓ : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (od : M.IsOrdinal d) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (dx : M.mem d X) (base : Eo_seed_d I ω d X U)
include Z hw od ol oa lx dx base

/-- 每个测试在某个共同正集上取恒值。先排序支撑，再齐化原测试的逆像。 -/
theoremₛ Eo_seed_d.decide_l (nw : M.mem n ω) (fa : Fn0_d n ℓ a) (ax : M.mem A X) :
    ∃ H, M.mem H U ∧ ∀ e f, Eo_on_d d ℓ H a e → Eo_on_d d ℓ H a f →
      ∀ s t, Cp0_d n ℓ d a e s → Cp0_d n ℓ d a f t → (M.mem s A ↔ M.mem t A) := by
  haveₛ⟨m,b,q,mw,inj,inc,fq,qb,sub⟩ := eo_sort_l Z hw ol nw fa
  have fb := inj.1
  haveₛ⟨B,bx,pull⟩ := eo_pull_l Z hw oa lx dx nw mw fq ax
  haveₛ⟨H,hu,same⟩ := base.same _ mw _ bx
  refine ⟨H,hu,?_⟩
  intro e f p r s t es ft
  haveₛ⟨v,ev⟩ := cp0_exists_l k fb p.1
  haveₛ⟨w,fw⟩ := cp0_exists_l k fb r.1
  haveₛ⟨fv,iv⟩ := (p.restrict_l sub).increasing_l Z od fb inc ev
  haveₛ⟨gw,iw⟩ := (r.restrict_l sub).increasing_l Z od fb inc fw
  exact (eo_pull_eval_l Z fq fb qb pull p.1 ev es).symm.trans
    ((same v w fv gw iv iw).trans (eo_pull_eval_l Z fq fb qb pull r.1 fw ft))

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (od : M.IsOrdinal d) (ol : M.IsOrdinal ℓ)
    (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (dx : M.mem d X) (base : Eo_seed_d I ω d X U)
include CM hw od ol oa lx dx base

/-- 正性只在源的 n 次幂子集上构成超滤。无需判定外部任意测试。 -/
theoremₛ Eo_column_d.ultra_l (nw : M.mem n ω) (fa : Fn0_d n ℓ a)
    (col : Eo_column_d d ℓ X U n a V) :
    ∃ S, Ep_space_d d n S ∧ FilterZF.Sf_ultra_d X S V := by
  have src := ja_generated_source_l Z hw oa lx dx
  haveₛ⟨S,sx,sp⟩ := src.space n nw
  have sub A (av : M.mem A V) : M.MemberSubset A S :=
    fun t ta => (sp t).mpr (((col _).mp av).2.1 t ta)
  refine ⟨S,sp,⟨⟨sub,?_,?_⟩,?_,?_,?_⟩⟩
  · exact (col S).mpr ⟨sx,fun t => (sp t).mp,d,base.base.top,fun _ _ t h => (sp t).mpr h.1⟩
  · intro A B av bv
    haveₛ⟨ax,ar,H,hu,p⟩ := (col A).mp av
    haveₛ⟨bx,_,J,ju,q⟩ := (col B).mp bv
    haveₛ⟨T,tu,th,tj⟩ := base.base.meet _ _ hu ju
    haveₛ⟨L,lh,diff⟩ := src.closed.exists_l k .diff ax bx ax
    haveₛ⟨W,wx,cut⟩ := src.closed.exists_l k .diff ax lh ax
    have both x : M.mem x W ↔ M.mem x A ∧ M.mem x B :=
      (cut x).trans (and_congr_right fun h => (not_congr
        ((diff x).trans (and_iff_right h))).trans Classical.not_not)
    exact ⟨W,(col _).mpr ⟨wx,fun t w => ar _ ((both t).mp w).1,T,tu,fun e h t u =>
      (both t).mpr ⟨p e (h.mono_l th) t u,q e (h.mono_l tj) t u⟩⟩,
      fun t w => ((both t).mp w).1,fun t w => ((both t).mp w).2⟩
  · intro A av
    haveₛ⟨_,_,H,hu,all⟩ := (col A).mp av
    haveₛ⟨e,on⟩ := base.sample.on_l CM hw ol nw fa hu
    haveₛ⟨t,ct⟩ := cp0_exists_l k fa on.1
    exact ⟨t,all _ on _ ct⟩
  · intro A B av bx bs ab
    haveₛ⟨_,_,H,hu,p⟩ := (col _).mp av
    exact (col _).mpr ⟨bx,fun _ h => (sp _).mp (bs _ h),H,hu,fun e h t u => ab t (p e h t u)⟩
  intro A B ax small bx diff
  haveₛ⟨H,hu,same⟩ := base.decide_l Z hw od ol oa lx dx nw fa ax
  by_cases yes : ∃ e t, Eo_on_d d ℓ H a e ∧ Cp0_d n ℓ d a e t ∧ M.mem t A
  · haveₛ⟨e,t,p,ct,ta⟩ := yes
    exact .inl ((col _).mpr ⟨ax,fun _ h => (sp _).mp (small _ h),H,hu,
      fun f q s cs => (same _ _ p q _ _ ct cs).mp ta⟩)
  exact .inr ((col _).mpr ⟨bx,fun _ h => (sp _).mp ((diff _).mp h).1,H,hu,fun e p t ct =>
    (diff _).mpr ⟨(sp _).mpr ct.1,fun ta => yes ⟨e,t,p,ct,ta⟩⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal
