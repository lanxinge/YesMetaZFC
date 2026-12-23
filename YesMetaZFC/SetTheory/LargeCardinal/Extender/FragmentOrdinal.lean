import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDecoding
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation

/-! # 低支撑名字的等号判定
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f g x y a b A V n h H D F p χ m L : M.Domain}
variable {T K l : M.Domain}

/-- 给一份候选短名字 p，把被询问的序数 y 添成单点支撑，
用整行的等号测试读出它是否等于 p 的值。 -/
set_predicate Eg_position_d / eg_position_m (ω H d L X m f T p y) in M using (Extensional M) :=
  ⟪∃ n ∈ ω, ∃ a ∈ X, ∃ g ∈ H, rd_triple0_sat_l(p,n,a,g) ∧
    eg_decode_sat_l[true] (ω,H,d,L,d,X,m,f,n,a,g,T,y)⟫

theoremₛ eg_position_delta_l {l} (ω H d L X m f T p y : Term l) :
    (eg_position_m ω H d L X m f T p y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (eg_decode_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 名字只用 χ 以下的支撑，比较时才用到 L 以下的全部支撑。
每个序数各有一个能唯一解出它的码，所有码落在同一个较早的层 D 中。 -/
theoremₛ Eg_edge_d.ordinal_codes_l (hw : M.IsOmega ω)
    (edge : Eg_edge_d k ω V Y j d L F) (bound : Eg_bound_d ω V j d L χ)
    (cl : M.MemberSubset χ L) (hx : Ra_height_d L X) (closed : Rd_closed_d X)
    (ob : M.IsOrdinal b) (lh : InnerModel.Ja_value_d A b H)
    (agree : Ra_agree_d d H V) (piece : Eg_piece_d ω L F H T)
    (td : M.TransitiveSet D) (cd : Rd_closed_d D) (dx : M.MemberSubset D X)
    (hd : M.mem H D) (ld : M.mem χ D) (wd : M.mem ω D) :
    ∃ m f, M.mem m ω ∧ M.mem f H ∧ ∀ x, M.mem x L →
      ∃ p, M.mem p D ∧ ∀ y, M.mem y L → (Eg_position_d ω H d L X m f T p y ↔ y = x) := by
  haveₛ⟨d',crit,sub⟩ := edge.critical
  have low := ja_generated_source_l Z hw ob lh agree.index
  haveₛ⟨m,f,one,mw,fh,fn,proj⟩ :=
    crit.projection_l Z hw edge.src edge.map low agree.index agree.sub
  have lx : M.MemberSubset L X := fun _ h => ((hx _).mp h).1
  have cb : M.MemberSubset χ d' := fun _ h => sub _ (cl _ h)
  refine ⟨m,f,mw,fh,fun x xl => ?_⟩
  haveₛ⟨n,a,g,⟨nw,inj,gh,fg⟩,val⟩ := (edge.hull.names_iff_l Z hw edge.src edge.map crit edge.target
    cb edge.length bound ob lh agree agree.index crit.image x).mp (sub _ xl)
  have ad := rd_finite_seq_mem_l Z hw cd ld nw (fn0_function_l k (inj.1.mono_target_l (td _ ld)))
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a g
  have pd := cd .triple n a g (td _ wd _ nw) ad (td _ hd _ gh) p (rd_triple_value_l Z.1 tag)
  have wide : Eg_name_d ω H d L d n a g := ⟨nw,(co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l cl),((co_inj0_iff_l k).mp inj).2⟩,gh,fg⟩
  refine ⟨p,pd,fun y yl => ?_⟩
  have eq := piece.decode_l Z true hw ob lh agree.index agree.index agree.sub edge.src edge.map crit
    sub (fun _ h => h) edge.trace closed lx one mw fh fn proj wide val (fun _ h => h) yl
  refine ⟨?_,fun yes => ⟨n,nw,a,dx _ ad,g,gh,tag,eq.mpr yes⟩⟩
  rintro ⟨_,_,_,_,_,_,mark,hit⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l mark
  exact eq.mp hit

end YesMetaZFC.SetTheory.LargeCardinal
