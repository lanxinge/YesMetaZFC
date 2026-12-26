import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelFibers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaFibers

/-! # 投射层中的截面函数及其像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f f' g P P' i b r A V n z t h D : M.Domain}
variable {D' q u v α β E E' B T U T' A' ρ τ θ K C r' l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ : M.Domain → M.Domain → Prop}
include Z lang

/-- 只对投射初段中的矩形编号，就能一起取得截面函数与其正确的像。 -/
theoremₛ Rth_lift_d.fibers_l (hw : M.IsOmega ω) (lx : Ra_level_d A' X)
    (cx : Ra_closed_d A X) (cy : Rd_closed_d Y)
    (low : g.low X) (sub : h.low Y) (src : Rk_prev_d k ω c X θ E g) (dst : Ru_row_d k ω e Y β E' h)
    (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n E ρ) (lift : Rth_lift_d j E ρ E' τ)
    (lb : M.IsLimitOrdinal α) (lv : Ja_value_d C α V) (ht : Ra_height_d ρ V) (vx : M.MemberSubset V X)
    (dv : M.mem D V) (tv : M.mem T V) (dd : Rd_entry_d D D' j) (tt : Rd_entry_d T T' j)
    (test : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1))) :
    ∃ f f', Rd_entry_d f f' j ∧ Rj_fibers_d D T X f Φ ∧ Rj_fibers_d D' T' Y f' Ψ := by
  have fn := lang.map.inject.1
  haveₛ⟨P,pv,prod⟩ := ja_prod_l k (ja_value_closed_l K lb.1 lv).1 dv tv
  haveₛ⟨U,r,q,_,tr,pu,rs,qv,inj⟩ := ja_earlier_number_l Z hw lb lv ht pv
  haveₛ⟨b,bv,code⟩ := ja_restrict_injection_l Z lb.1 lv qv pv ((ht _).mp rs).1 inj (tr _ pu)
  haveₛ⟨P',_,pp⟩ := fn.2.2 _ (vx _ pv)
  haveₛ⟨r',_,rr⟩ := fn.2.2 _ (vx _ ((ht _).mp rs).1)
  have trace : Rj_trace_d sx sy j g h P P' :=
    lift.trace_l Z lang hw cy low sub src.row dst lev ((ht _).mp rs).2 rs rr pp (vx _ bv) code
  haveₛ⟨_,oa,ax⟩ := id lx
  have swap := test.rename_l (fun i => ([1,0] : List (Fin 2)).get i)
  haveₛ⟨f,fx,ff,read⟩ := src.fibers_l Z hw oa ax sx cx ot lev lb lv ht vx tv dv
    (Φ := fun z u => Φ u z) (swap.def_l fn).1
  have rows : Rj_fibers_d D T X f Φ := ⟨ff,fun u t ut => ((read u t).mp ut).2⟩
  chaseₛ [fn] at f as ⟨f',_,img⟩
  exact ⟨f,f',img,rows,rows.image_l Z lang lx trace prod pp dd tt img test⟩

end YesMetaZFC.SetTheory.InnerModel
