import YesMetaZFC.SetTheory.Ideal.ClubRowCofinality
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOccurrence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentWindow

/-! # 用片段出现高度直接构造短 club

每一行是某个低测试池的片段尚未出现的时刻。各行有界而合起来覆盖整个高度，
任一有界矩形已经属于原层。取前缀并，得到序型不超过 b 的闭无界集，
并在原层中恢复它的每一个真初段。每个真前缀又有共同界，故两端共尾度相等。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

open Ideal
variable {U W : M.Domain}

theoremₛ Eg_hull_d.fragment_club_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X) (ht : Ra_height_d β X)
    (oy : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (same : Ra_agree_d χ X Y)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (bb : M.mem b β) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (dc : M.MemberSubset d C) (ce : Rd_entry_d C E j) (xe : M.MemberSubset X E)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d') (cd : M.MemberSubset χ d')
    (cl : M.MemberSubset χ L) (ol : M.IsOrdinal L) (bound : Eg_bound_d ω X j d L χ)
    (span : Eg_hull_d ω X j d L Y) (trace : Eg_trace_d ω d L X j F) :
    ∃ J, Ra_approach_d k b β X J ∧ ∀ μ ν, M.IsCofinality I μ b → M.IsCofinality I ν β → μ = ν := by
  have ob := lim.1
  have sub := ob.transitive b bb
  have wx := ((ht ω).mp (KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) crit.ordinal
    (hw.subset_limitOrdinal k (crit.limit_l Z emb)) ob.transitive ((ht d).mpr ⟨crit.source,crit.ordinal⟩))).1
  have pool r (rb : M.mem r b) :
      ∃ W R, InnerModel.Ja_value_d A r W ∧ M.mem R X ∧ Eg_piece_d ω χ F W R := by
    obtain_dep ⟨W,lw⟩ := ja_value_exists_l K A r
    obtain_dep ⟨R,rx,piece⟩ := trace.piece_l Z emb crit hw lim lx oy ly same same.index
      cl agree.sub agree.small (ja_value_mem_l K rb lw lv)
    exact ⟨W,R,lw,rx,piece⟩
  obtainₛ P,_rel,edge := ⟪i,z ∈ β | i ∈ b ∧ Eg_absent_d(ω,χ,F,A,i,z)⟫ using I
  have read i z (ib : M.mem i b) (zb : M.mem z β) :
      Rd_entry_d i z P ↔ Eg_absent_d ω χ F A i z := (edge i z).trans
    ⟨fun h => h.2.2.2,fun h => ⟨sub i ib,zb,ib,h⟩⟩
  have rows : Oc_rows_d I b β P := by
    constructor
    · intro i x y ib yb xy iy
      obtain_dep ⟨W,H,lw,lh,out⟩ := (read i y ib yb).mp iy
      obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A x
      have th := ja_value_mono_l K ((ob.mem yb).transitive x xy) lt lh
      exact (read i x ib (ob.transitive y yb x xy)).mpr
        ⟨W,T,lw,lt,fun ⟨R,rt,p⟩ => out ⟨R,th R rt,p⟩⟩
    · intro i ib
      obtain_dep ⟨W,R,lw,rx,piece⟩ := pool i ib
      obtain_dep ⟨z,zb,H,lh,rh⟩ := (ja_limit_l K lim lx R).mp rx
      exact ⟨z,zb,fun iz => (eg_absent_iff_l Z lw lh).mp ((read i z ib zb).mp iz) ⟨R,rh,piece⟩⟩
    · intro z zb
      obtain_dep ⟨H,lh⟩ := ja_value_exists_l K A z
      obtain_dep ⟨i,U,ib,lu,out⟩ := span.occurrence_l Z hw lim lx lb lv (ja_value_mem_l K bb lv lx)
        agree cv dc ce xe wx same.index same.small emb crit (ja_value_trans_l K ly) cd cl ol bound trace
        (ja_value_mem_l K zb lh lx)
      exact ⟨i,ib,(read i z ib zb).mpr ⟨U,H,lu,lh,fun ⟨R,rh,p⟩ => out U R (fun _ h => h) p rh⟩⟩
  obtain_dep ⟨J,club⟩ := ja_rows_approach_l Z ob lx ht lb ob sub rows (by
    intro i a ib ab
    obtain_dep ⟨W,R,lw,rx,piece⟩ := pool i ib
    obtain_dep ⟨Q,qx,cut⟩ := piece.window_l Z ob lx (sub i ib) ab lw rx
    exact ⟨Q,qx,fun r z ri za => (cut r z ri za).trans
      (read r z (lb.1.transitive i ib r ri) (ob.transitive a ab z za)).symm⟩)
  refine ⟨J,club,fun _ _ => rows.cofinality_l I Z lb lim ?_⟩
  intro i ib
  obtain_dep ⟨W,R,lw,rx,piece⟩ := pool i ib
  obtain_dep ⟨p,px,pair⟩ := (ja_value_closed_l K ob lx).1.pair_l k (ja_value_mem_l K (sub i ib) lw lx) rx
  obtain_dep ⟨z,zb,H,lh,ph⟩ := (ja_limit_l K lim lx p).mp px
  have tr := ja_value_trans_l K lh
  obtain ⟨wh,rh⟩ := pair.mem_l M tr ph
  refine ⟨z,zb,fun r ri edge => ?_⟩
  obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A r
  have th := tr W wh _ (ja_value_mem_l K ri lt lw)
  have tw := ja_value_mono_l K ((lb.1.mem ib).transitive r ri) lt lw
  exact (eg_absent_iff_l Z lt lh).mp ((read r z (lb.1.transitive _ ib _ ri) zb).mp edge)
    (piece.restrict_l Z (ob.mem zb) lh th rh tw)

end YesMetaZFC.SetTheory.LargeCardinal
