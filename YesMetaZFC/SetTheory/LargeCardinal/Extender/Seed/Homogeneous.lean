import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Diagonal
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalFubini

/-! # 弱相容的单种子测度同时齐化低颜色
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R j d d' P i y a r A n z t h H u v w α : M.Domain}
variable {χ m B J L Q s U W I₀ K : M.Domain}

variable (e : Extensional M) (I₀ : kpair_convention_l.Interpretation M) in
private set_predicate Eo_uniform_d / eo_uniform_m (X Q U n) in M using I₀,e :=
  ⟪∀ R ∈ X, ∃ H ∈ U, ∀ s t, Fn0_d(n,H,s) → Fn0_d(n,H,t) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n) →
    Formula.satisfies_isIncreasingOrdinalSequence_iff(t,n) →
    ∀ y ∈ Q, rd_entry0_sat_l(s,y,R) ↔ rd_entry0_sat_l(t,y,R)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include Z oa lx emb crit seed
variable (hw : M.IsOmega ω) (ly : Ra_level_d A Y) (agree : Ra_agree_d χ X Y)
    (qq : Rd_entry_d Q Q j) (fix : ∀ y, M.mem y Q → Rd_entry_d y y j)
include hw ly agree qq fix

/-- 任意内部有限元关系在某个正集上的所有递增列处给出相同的 Q 截面。
Q 只需自身和成员逐点固定，不用它在外部的基数界。 -/
theoremₛ Ed_filter_d.uniform_l (nw : M.mem n ω) (rx : M.mem R X) :
    ∃ H, M.mem H U ∧ ∀ s t, Fn0_d n H s → Fn0_d n H t →
      M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
      ∀ y, M.mem y Q → (Rd_entry_d s y R ↔ Rd_entry_d t y R) := by
  have ultra := seed.source_l Z emb (ja_value_closed_l K oa lx).1 crit.image (crit.moves_l Z emb)
  obtainₛ W,read := ⟪m ∈ ω | Eo_uniform_d(X,Q,U,m)⟫ using I
  suffices result : Eo_uniform_d I X Q U n from result R rx
  refine hw.induction _ ⟨W,read⟩ ?_ ?_ n nw
  · intro z empty R _
    refine ⟨d,ultra.base.top,fun s t fs ft _ _ => ?_⟩
    obtain rfl := fs.ext_l Z.1 ft (fun i h => (empty i h).elim)
    exact fun _ _ => Iff.rfl
  intro r rw ih m rm A ax
  haveₛ⟨u,ru,uw⟩ := hw.1.2 r rw
  have mw := ru.eq Z.1 rm ▸ uw
  haveₛ⟨B,H,bx,hu,step⟩ := seed.diagonal_l Z oa lx emb crit hw ly agree qq fix rw mw ax
  haveₛ⟨L,lu,same⟩ := ih B bx
  haveₛ⟨J,ju,jh,jl⟩ := ultra.base.meet _ _ hu lu
  have cut t (ft : Fn0_d m J t) (inc : M.IsIncreasingOrdinalSequence I t m) :
      ∃ s, Fn0_d r L s ∧ M.IsIncreasingOrdinalSequence I s r ∧
        ∀ y, M.mem y Q → (Rd_entry_d s y B ↔ Rd_entry_d t y A) := by
    haveₛ⟨s,a,fs,is',aj,below,append⟩ := nm_append_read_l Z (hw.members_areOrdinals k _ rw) rm ft inc
    have app := ra_fs_append_of_l k (fn0_function_l k fs).1.1 append.1.1 append.2
    exact ⟨s,fs.mono_target_l jl,is',step a (jh _ aj) s (fs.retarget_l below)
      t (ft.mono_target_l (ultra.base.bounds _ ju)) app⟩
  refine ⟨J,ju,?_⟩
  intro s t fs ft is' it y yq
  haveₛ⟨v,fv,iv,hv⟩ := cut _ fs is'
  haveₛ⟨w,fw,iw,hw'⟩ := cut _ ft it
  exact (hv _ yq).symm.trans ((same v w fv fw iv iw y yq).trans (hw' _ yq))

end YesMetaZFC.SetTheory.LargeCardinal
