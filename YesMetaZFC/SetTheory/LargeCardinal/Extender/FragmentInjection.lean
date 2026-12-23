import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOrdinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentOccurrence
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 完整片段给出行号的内部压缩
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d γ f g i x y b A V h H D F p χ μ m : M.Domain}
variable {B L T U N ξ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 整行在 L 上对低层 H 的回答表属于较高层 N。
在 N 中给 L 以下的每个序数选一个恰好识别它的短码，再复合较早层的编号。
编号用的层 X 可以与该行的作用源 U 不同。 -/
theoremₛ Eg_edge_d.index_number_l (hw : M.IsOmega ω)
    (edge : Eg_edge_d k ω U Y j d L F) (bound : Eg_bound_d ω U j d L χ) (cl : M.mem χ L)
    (lx : InnerModel.Ja_value_d A L X) (ht : Ra_height_d L X)
    (ob : M.IsOrdinal b) (lh : InnerModel.Ja_value_d B b H)
    (hx : M.mem H X) (agree : Ra_agree_d d H U)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d C γ N)
    (ll : M.mem L N) (xn : M.mem X N) (tn : M.mem T N) (piece : Eg_piece_d ω L F H T) :
    ∃ μ, M.mem μ L ∧ Ra_number_d μ N L := by
  haveₛ⟨_,crit,_⟩ := edge.critical
  have sub := ja_value_trans_l K ln _ xn
  have wh := ja_value_trans_l K lh _ agree.index _ (crit.above_omega_l Z hw edge.map)
  have tx := ja_value_trans_l K lx
  have wx := tx _ hx _ wh
  have lim := ht.nonempty_limit_l Z edge.length lx hx
  haveₛ⟨i,D,il,ld,hd,cd,wd,_⟩ := eg_window_l Z lim lx hx ((ht _).mp cl).1 wx hx
  have dx := ja_value_mem_l K il ld lx
  haveₛ⟨m,f,mw,fh,code⟩ := edge.ordinal_codes_l Z hw bound (edge.length.transitive _ cl) ht
    (ja_value_closed_l K edge.length lx).1 ob lh
    agree piece (ja_value_trans_l K ld) (ja_value_closed_l K (lim.1.mem il) ld).1
    (tx _ dx) hd cd wd
  let φ : Delta0BinarySchema 8 := {
    code := closedₛ set! (x p ω H d L X m f T) ⟪∀ y ∈ L,
      ⌜eg_position_m⌝ₚ(ω,H,d,L,X,m,f,T,p,y) ↔ y = x⟫
    delta0 := deltaₛ .forallMem _ (.iff (eg_position_delta_l ..) (.atom ..)) }
  let ξ := envₛ[ω,H,d,L,X,m,f,T]
  have sat p x : φ.toBinarySchema.denote ξ p x ↔
      ∀ y, M.mem y L → (Eg_position_d ω H d L X m f T p y ↔ y = x) := by
    simp only [schema_read,φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      eg_position_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have pars : ∀ i, M.mem (ξ.bound i) N := by
    rowₛ [sub _ wx,sub _ hx,sub _ (tx _ hx _ agree.index),sub _ (tx _ wx _ mw),
      sub _ (tx _ hx _ fh)]
  haveₛ⟨e,en,fn,read⟩ := ja_uniform_l Z og ln ll (sub _ dx) φ ξ pars (fun x xl => by
    haveₛ⟨p,pd,hit⟩ := code x xl
    exact ⟨p,pd,(sat _ _).mpr hit⟩)
  haveₛ⟨V,μ,g,vx,tv,dv,ml,gx,inj⟩ := ja_earlier_number_l Z hw lim lx ht dx
  have lift : M.IsSetInjectionFromTo I e L V := by
    refine ⟨fn0_function_l k (fn.mono_target_l (tv _ dv)),fun x y p xp yp => ?_⟩
    have xl := (fn.bound_l xp).1
    exact ((sat _ _).mp (read _ _ yp) x xl).mp (((sat _ _).mp (read _ _ xp) x xl).mpr rfl)
  haveₛ⟨h,hn,small⟩ := ja_comp_inj_l Z og ln ll (sub _ vx) (sub _ ((ht _).mp ml).1)
    en (sub _ gx) lift inj
  exact ⟨μ,ml,h,hn,(co_inj0_iff_l k).mpr small⟩

end YesMetaZFC.SetTheory.LargeCardinal
