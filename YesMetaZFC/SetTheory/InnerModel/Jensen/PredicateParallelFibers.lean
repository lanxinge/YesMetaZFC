import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelRectangle
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 截面函数在取像后仍逐行正确
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f f' g P P' A V z t h D D' u v w B : M.Domain}
variable {Q T Q' T' V' A' K C l : M.Domain}

/-- 第 u 行的值就是 Φ 在 T 内的真值集。 -/
structure Rj_fibers_d (D T X f : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop where
  fn : Fn0_d D X f
  read : ∀ u t, Rd_entry_d u t f → ∀ z, M.mem z t ↔ M.mem z T ∧ Φ u z

private set_predicate Rj_fit_d / rj_fit_m (D R f T Q) in M :=
  ⟪∀ u ∈ D, ∀ t ∈ R, rd_entry0_sat_l(u,t,f) →
    (t ⊆ T ∧ ∀ z ∈ T, (z ∈ t ↔ rd_entry0_sat_l(u,z,Q)))⟫

private theoremₛ rj_fit_delta_l {l} (D R f T Q : Term l) : (rj_fit_m D R f T Q).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ : M.Domain → M.Domain → Prop}
include Z lang

/-- 整张截面函数的像也逐行正确。图的取值范围可以远高于矩形的编号界。 -/
theoremₛ Rj_fibers_d.image_l (lx : Ra_level_d A' X)
    (trace : Rj_trace_d sx sy j g h P P') (prod : M.IsCartesianProduct I P D T)
    (pp : Rd_entry_d P P' j) (dd : Rd_entry_d D D' j) (tt : Rd_entry_d T T' j)
    (ff : Rd_entry_d f f' j)
    (test : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Ψ (v 0) (v 1)))
    (rows : Rj_fibers_d D T X f Φ) : Rj_fibers_d D' T' Y f' Ψ := by
  have map := lang.map
  have fn := map.inject.1
  have dx := fn.input_mem_of_pairMember dd
  have tx := fn.input_mem_of_pairMember tt
  have fx := fn.input_mem_of_pairMember ff
  obtain ⟨_,oa,ax⟩ := lx
  haveₛ⟨Q,qx,_,cells⟩ := ja_members_l Z oa ax dx tx fx
  chaseₛ [fn] at Q as ⟨Q',_,qq⟩
  haveₛ⟨V,vx,ran⟩ := lang.cx.exists_l k .range fx fx fx
  chaseₛ [fn] at V as ⟨V',vy,vv⟩
  have small := rows.fn.retarget_l (C := V) fun u t ut => (ran t).mpr ⟨u,ut⟩
  have big : Fn0_d D' V' f' := by
    transferₛ from small via map.delta using [dd,vv,ff,fn0_delta_l] reading fn0_sat_l
  have correct u (ud : M.mem u D) t (ut : Rd_entry_d u t f) z (zt : M.mem z T) :
      M.mem z t ↔ Rd_entry_d u z Q := by
    refine ⟨fun h => (cells u z zt).mpr ⟨ud,t,ut,h⟩,fun h => ?_⟩
    haveₛ⟨_,w,uw,zw⟩ := (cells u z zt).mp h
    exact (fn0_function_l k small).1.2 _ _ _ uw ut ▸ zw
  have fit : Rj_fit_d D V f T Q := fun u ud t _ ut =>
    ⟨fun z zt => ((rows.read u t ut z).mp zt).1,correct u ud t ut⟩
  have fit' : Rj_fit_d D' V' f' T' Q' := by
    transferₛ from fit via map.delta using [dd,vv,ff,tt,qq,rj_fit_delta_l] reading rj_fit_sat_l
  have answered := trace.rectangle_l Z lang prod pp dd tt qq test (fun u ud z zt => by
    haveₛ⟨t,_,ut⟩ := small.2.1 u ud
    exact (correct _ ud _ ut _ zt).symm.trans ((rows.read _ _ ut z).trans (and_iff_right zt)))
  refine ⟨big.mono_target_l (lang.ty _ vy),fun u t ut z => ?_⟩
  haveₛ⟨ud,tv⟩ := big.bound_l ut
  haveₛ⟨sub,read⟩ := fit' u ud t tv ut
  exact (and_iff_right_of_imp (sub z)).symm.trans
    (and_congr_right fun zt => (read _ zt).trans (answered _ ud _ zt))

end YesMetaZFC.SetTheory.InnerModel
