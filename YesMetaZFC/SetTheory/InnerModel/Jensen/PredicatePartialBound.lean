import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBasisProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateIndexedWitness

/-! # 仅约束实际有低名字的成功输出 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R g i a b A t H D p u α β E B T : M.Domain}
variable {U W σ ν θ K C z v q y n w κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X) (acc : Ra_acceptable_d k A α)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n)
include ht acc old layer high
variable (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (hu : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ α X) (ns : M.MemberSubset ν σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y) (hy : Ra_height_d σ Y)
    (yx : M.MemberSubset Y X)
    {g : Ru_kind M} (prior : Rk_prev_d k ω c X θ D g)
include lim lu hu kn num cut ns lb ly hy yx prior

/-- 只给这一次成功所用的理论输入一个低名字。其他输入可以无名，
其他列也可以多值。唯一性甚至只需在投射层中比较可能的输出。 -/
theoremₛ Rk_prev_d.partial_bound_l {Φ : M.Domain → M.Domain → Prop}
    {Ψ : M.Domain → M.Domain → M.Domain → Prop}
    (name : Ru_def_d hs g (n := 2) (fun v => Φ (v 0) (v 1)))
    (test : Rs_def_d hs (n := 3) (fun v => Ψ (v 0) (v 1) (v 2))) (eu : M.mem E U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨ ∃ b, M.mem b ν ∧
      ∀ t, M.mem t E → ∀ y, M.mem y ν →
        (∃ w, Rg_input_d X D σ w ∧ Ψ w t y ∧
          ∃ u, M.mem u Y ∧ ∀ v, M.mem v X → (Φ u v ↔ v = w)) →
        (∀ z, M.mem z Y → ∀ w, Rg_input_d X D σ w → Ψ w t z → z = y) → M.mem y b := by
  have nb := ja_index_le_of_ordinals_l Z hw lim.1 lb.1 lu ly
    fun i iu oi => ((hy _).mp (ns i ((hu i).mpr ⟨iu,oi⟩))).1
  have low : Ra_power_cut_d A ν U κ β Y := ⟨lb.1,nb,ly,fun W wy => cut.old W (yx _ wy)⟩
  have uy := ja_value_mono_l K nb lu ly
  have cy := (ja_value_closed_l K lb.1 ly).1
  have tag : Rs_def_d hs (n := 4) (fun v => KPair_d M (v 3) (v 1) (v 0)) :=
    rs_delta_l Z hs (n := 4) (ja_value_trans_l K lx) envₛ[E] (by rowₛ [yx _ (uy _ eu)])
      (set! (t y _ a _) ⟪⌜kpair0_m⌝ₚ(a,y,t)⟫) (kpair0_delta_l ..) (by closedₛ)
      (fun _ => kpair0_sat_l Z.1 ..)
  let ask := fun w a => ∃ y, M.mem y X ∧ ∃ t, M.mem t X ∧ KPair_d M a y t ∧ Ψ w t y
  let arg : Fin 3 → Fin 4 := fun i => [2,0,1].get i
  have matrix : Rs_def_d hs (n := 2) (fun v => ask (v 0) (v 1)) :=
    (tag.and_l (test.reindex_l arg)).exists_l.exists_l
  haveₛ⟨H,reg⟩ := prior.register_l Z hw oa lx hs cl name matrix yx σ (Ψ := ask)
  have same := fun E ey W wx => layer.subset_l Z hw oa lx hs cl ht acc old high lb ly hy
    (E := E) (W := W) ey wx
  have closed := reg.closed_l Z hw oa lx hs cl prior name matrix ht layer lb ly hy yx same
  obtainₛ T,read := ⟪a ∈ Y | ∃ v ∈ Y, rd_entry0_sat_l(a,v,H)⟫
  have columns z (zy : M.mem z Y) := (read z).trans (and_iff_right zy)
  rcases low.column_bound_l Z hw lim lu hu kn num lb closed columns eu with club | ⟨b,bn,bound⟩
  · exact .inl club
  refine .inr ⟨b,bn,?_⟩
  rintro t te y yn ⟨w,input,yes,named⟩ single
  have yy := uy _ ((hu _).mp yn).1
  have ty := uy _ (ja_value_trans_l K lu _ eu _ te)
  haveₛ⟨a,ay,pair⟩ := cy.pair_l k yy ty
  have hit : ask w a := ⟨y,yx _ yy,t,yx _ ty,pair,yes⟩
  refine bound t te y yn ⟨a,pair,(columns _ ay).mpr
    (reg.put_l Z hy yx cl.1 cy ay input hit named)⟩ ?_
  rintro z zy ⟨p,tag',pt⟩
  haveₛ⟨_,ok⟩ := (read _).mp pt
  haveₛ⟨q,valid,_,_,_,_,other,truth⟩ := reg.get_l ok
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M other tag'
  exact single _ zy _ valid truth

end YesMetaZFC.SetTheory.InnerModel
