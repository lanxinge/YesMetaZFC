import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrigin
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP

/-! # 在高共尾度的上层内恢复生成鼠模型

按比较像重建参数壳和坍塌。测度由坍塌在原谓词上的像给出，
因此三元组本身留在层中的小传递部分。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ θ F b B H X V ρ q s : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theorem Dj_result_d.inside_l {D : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (next : M.IsHartogsNumber I θ κ) (high : Ra_high_d k κ F b B) (part : Ra_part_d k κ B H)
    (tb : M.mem θ B) (vb : M.mem V B) (db : M.mem D B) (size : M.CardinalLessOrEqual I D κ)
    (res : Dj_result_d θ V D s) : M.mem s H := by
  obtain_dep ⟨d, Y, W, g, code, ty, fn, onto, rel, td, read⟩ := res
  obtain ⟨yb, gb⟩ := high.mostowski_l C inf.1.1 db size ty (f := g) ⟨fn, onto, rel⟩
  let η : Env M 2 := ⟨Fin.cases g (fun _ => V), fun _ => V⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  have sat x : φ.toUnarySchema.denote η x ↔ ∃ y, M.mem y V ∧ Rd_entry_d y x g := by
    simp only [schema_read, φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨U, ub, sep⟩ := ja_separation_l Z high.limit.1 high.level yb φ η (Fin.cases gb (fun _ => vb))
  have wy : M.MemberSubset W Y := fun x xw => ((read x).mp xw).elim fun _ p => (fn.bound_l p.2).2
  have eq : U = W := Z.1.eq_of_same_members _ _ fun x => (sep x).trans
    ((and_congr_right fun _ => (sat x).trans (read x).symm).trans (and_iff_right_of_imp (wy x)))
  have yk := ZF.ordinal_image_bound_l I Z inf.1.1 size (fn0_function_l k fn)
    (fun y hy => (onto y hy).imp fun x xy => ⟨(fn.bound_l xy).1, xy⟩)
  have yh := (part Y).mpr ⟨yb, Y, yb, ty, yk, fun _ h => h⟩
  have wh := part.subset_l C yh (eq ▸ ub) wy
  have tr := part.trans_l C (ja_value_trans_l K high.level)
  have dh := tr Y yh d (fn.bound_l td).2
  let ne : Nonempty {x // M.mem x H} := ⟨⟨Y, yh⟩⟩
  have cl := rt_rd_closed_l tr ne (KPi.models_iff_l.mp (part.model_l C high next tb hw inf ne)).1 k
  balance [cl .triple, rd_triple_value_l, Z.1]

theorem Dj_origin_d.inside_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (next : M.IsHartogsNumber I θ κ) (high : Ra_high_d k κ F b B) (part : Ra_part_d k κ B H)
    (st : Dj_stage_d θ X V) (xb : M.mem X B) (vb : M.mem V B)
    (rt : M.mem ρ θ) (orig : Dj_origin_d k ω θ X V ρ q s) : M.mem s H := by
  have tr := ja_value_trans_l K high.level
  have tb := tr X xb θ st.index
  have wt := (next.2 ω (hw.isOrdinal k)).mpr inf.2
  obtain_dep ⟨r, or', lev⟩ := st.level
  have wx := ja_value_trans_l K lev θ st.index ω wt
  have rx := ja_value_trans_l K lev θ st.index ρ rt
  have qx : M.mem q X := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, g⟩, _, pq, _⟩ := orig
    exact g.inject.1.output_mem_of_pairMember pq
  obtain_dep ⟨T, α, L, D, add, oa, order, hull⟩ :=
    ra_sw_projectum_hull_l Z or' hw lev (ja_value_trans_l K lev ρ rx) qx
  obtain_dep ⟨E, eb, join⟩ := rd_insert_closed_l k (ja_value_closed_l K high.limit.1 high.level).1
    (tr X xb ρ rx) (tr X xb q qx)
  have eq : E = T := Z.1.eq_of_same_members _ _ fun t => (join t).trans (add t).symm
  have tm := ZF.infinite_insert_l I Z hw inf ((next.2 ρ (st.ordinal.mem rt)).mp rt) add
  obtain ⟨db, sm⟩ := high.hull_l C hw inf (tr X xb ω wx) vb xb (eq ▸ eb) or' lev
    (ja_value_trans_l K lev ω wx) oa order tm hull
  exact (orig.collapse_l Z hw st oa order add hull).inside_l C hw inf next high part tb vb db sm

end YesMetaZFC.SetTheory.InnerModel
