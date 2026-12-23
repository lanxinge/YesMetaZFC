import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOccurrence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 完整低层片段遗漏一个旧子集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d d' f g i x y a r A n z H D F p w α : M.Domain}
variable {β m B L U W N K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 若片段和低层 H 同在一个能以 r 编号其每个集合的极限层 N，
则 N 有一个 r 子集，不是任何低支撑 H 名字在 r 上的迹。
各张图的值域界在收到对角集之后才选定。 -/
theoremₛ Eg_piece_d.omit_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (rd : M.MemberSubset r d') (rl : M.MemberSubset r L) (trace : Eg_trace_d ω d L X j F)
    (oa : M.IsOrdinal α) (lh : InnerModel.Ja_value_d A α H) (dh : M.mem d H)
    (hx : M.MemberSubset H X) (hw' : M.MemberSubset H W) (piece : Eg_piece_d ω r F W R)
    (lim : M.IsLimitOrdinal β) (ln : InnerModel.Ja_value_d B β N) (small : Ra_enumerable_d r N)
    (rn : M.mem r N) (hn : M.mem H N) (inside : M.mem R N) :
    ∃ x, M.mem x N ∧ M.MemberSubset x r ∧
      ∀ z, Eg_named_d ω H j d r H z → (∀ i, M.mem i r → (M.mem i z ↔ M.mem i x)) → False := by
  have low := ja_generated_source_l Z hw oa lh dh
  have tn := ja_value_trans_l K ln
  have wh := low.transitive _ dh _ (crit.above_omega_l Z hw emb)
  have wn := tn _ hn _ wh
  haveₛ⟨m,f,one,mw,fh,⟨D,sp,fn⟩,proj⟩ := crit.projection_l Z hw src emb low dh hx
  haveₛ⟨i,U,ib,lu,ru,hu,eu,wu⟩ := eg_window_l Z lim ln rn hn inside wn
  have un := ja_value_mem_l K ib lu ln
  have tu := ja_value_trans_l K lu
  have close := (ja_value_closed_l K (lim.1.mem ib) lu).1
  haveₛ⟨x,xn,xr,diag⟩ := eg_diagonal_l Z lim.1 ln small wn (tn _ hn _ dh) rn un
    (tn _ wn _ mw) (tn _ hn _ fh)
  refine ⟨x,xn,xr,?_⟩
  rintro z ⟨n,a,g,name,val⟩ eq
  haveₛ⟨p,ph,key⟩ := low.closed.pair_l k dh name.2.2.1
  haveₛ⟨C,ch,tc,pc⟩ := ja_transitive_enclosure_l Z lh ph
  haveₛ⟨dc,gc⟩ := po_pair_bound_l tc pc key
  have ff : Ep_fun_d d C m f := ⟨D,sp,fn.mono_target_l (tc _ dc)⟩
  have ah := rd_finite_seq_mem_l Z hw close ru name.1
    (fn0_function_l k (name.2.1.1.mono_target_l (tu _ ru)))
  haveₛ⟨w,uw,read⟩ := eg_replay_l Z tu close wu hu eu name.1 ah name.2.2.1 ch d r m f
  refine diag w uw fun y yr => (read _).trans (Iff.trans ?_ (eq _ yr))
  exact piece.decode_l Z false hw oa lh dh ch hx src emb crit rd rl trace close (tu _ ru) one mw fh ff
    proj (name.bound_l tc gc) val hw' yr

end YesMetaZFC.SetTheory.LargeCardinal
