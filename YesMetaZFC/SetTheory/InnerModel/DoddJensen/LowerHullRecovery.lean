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
variable {M : Structure.{u}} {ω κ ζ θ F b B H X V ρ q s : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_result_d.inside_l {D} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
    (next : M.IsHartogsNumber I ζ κ) (high : Ra_high_d k κ F b B) (part : Ra_part_d k κ B H)
    (tb : M.mem ζ B) (vb : M.mem V B) (db : M.mem D B) (size : M.CardinalLessOrEqual I D κ)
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

theoremₛ Dj_origin_d.hull_l (hw inf next)
    (zt : M.MemberSubset ζ θ) (sm : Hmem_d I ζ s) (high)
    (st : Dj_stage_d θ X V) (xb : M.mem X B) (vb)
    (rt : M.mem ρ θ) (orig : Dj_origin_d k ω θ X V ρ q s) :
    ∃ T α L D, M.mem T B ∧ M.mem D B ∧ M.CardinalLessOrEqual I D κ ∧
      (∀ t, M.mem t T ↔ M.mem t ρ ∨ t = q) ∧ M.IsOrdinal α ∧
      Ra_order_value_d V α X L ∧ Ra_sw_hull_d k ω V X L T D := by
  have tr := ja_value_trans_l K high.level
  have wt := zt ω ((next.2 ω (hw.isOrdinal k)).mpr inf.2)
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
  have bound : M.CardinalLessOrEqual I ρ κ := by
    obtain_dep ⟨S, i, tc, iz, _, f⟩ := sm
    obtain_dep ⟨d, P, U, _, _, ⟨_, _, tag⟩, _, _, gen, _⟩ := orig
    have ds := (po_pair_bound_l tc.1 tc.2.1 tag).1
    obtainₛ _, inc := ⟪ρ ↪ S⟫ using I via (tc.1 ρ (tc.1 d ds ρ gen.1))
    obtain_dep ⟨_, ik⟩ := (next.2 i (next.1.mem iz)).mp iz
    obtain_dep ⟨_, fi⟩ := ZF.exists_compositionInjection Z I f ik
    exact ZF.exists_compositionInjection Z I inc fi
  have tm := ZF.infinite_insert_l I Z hw inf bound add
  obtain ⟨db, sm⟩ := high.hull_l C hw inf (tr X xb ω wx) vb xb (eq ▸ eb) or' lev
    (ja_value_trans_l K lev ω wx) oa order tm hull
  exact ⟨T, α, L, D, eq ▸ eb, db, sm, add, oa, order, hull⟩

theoremₛ Dj_origin_d.inside_l (hw inf next zt sm high part st xb vb rt orig) : M.mem s H := by
  have tr := ja_value_trans_l K high.level
  have tb := KP.ordinal_mem_transitive_of_subset_l k next.1 st.ordinal zt tr (tr X xb θ st.index)
  obtain_dep ⟨T, α, L, D, _, db, sm, add, oa, order, hull⟩ := orig.hull_l C hw inf next zt sm high st xb vb rt
  exact (orig.collapse_l Z hw st oa order add hull).inside_l C hw inf next high part tb vb db sm

end YesMetaZFC.SetTheory.InnerModel
