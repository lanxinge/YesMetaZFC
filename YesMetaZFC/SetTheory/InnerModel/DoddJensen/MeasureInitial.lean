import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterableCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterateTail
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity

/-! # 含临界点的可迭代测度初段

先把测度限制到初段实际拥有的子集。交集、尾集和常值纤维都在初段内成集，
因此标准测度公理保留；初段的包含图再把可迭代性沿复制拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 同一谓词的层号包含给出带测度迹的初段关系。 -/
theorem dj_initial_of_cut_l (Z : M.Models ZF) {F a b X U Y V : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (le : M.MemberSubset a b)
    (hx : Ja_value_d F a X) (hy : Ja_value_d F b Y)
    (cutX : Ra_cut_d F X U) (cutY : Ra_cut_d F Y V) : Dj_initial_d X U Y V := by
  let K := ZF.models_kpi_l Z
  have sub := ja_value_mono_l K le hx hy
  have same x (xx : M.mem x X) : M.mem x F ↔ M.mem x V :=
    ⟨cutY.2 x (sub x xx), fun h => (cutY.1 x h).2⟩
  have cut : Ra_cut_d V X U :=
    ⟨fun x h => ⟨(cutX.1 x h).1, (same x (cutX.1 x h).1).mp (cutX.1 x h).2⟩,
      fun x hx h => cutX.2 x hx ((same x hx).mpr h)⟩
  exact ⟨a, b, oa, ob, le, ja_value_congr_l K oa hx same, ja_value_trace_l K ob hy cutY, cut⟩

theorem Dj_stage_d.restrict_l (Z : M.Models ZF) {D X U Y W a : M.Domain}
    (s : Dj_stage_d D Y U) (oa : M.IsOrdinal a) (lev : Ja_value_d U a X)
    (sub : M.MemberSubset X Y) (dX : M.mem D X) (cut : Ra_cut_d U X W) : Dj_stage_d D X W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa lev).1
  have tx := ja_value_trans_l K lev
  have spec := ra_cut_iff_l.mp cut
  have positive {A B : M.Domain} (hA : M.mem A U) (bX : M.mem B X)
      (bD : M.MemberSubset B D) (ab : M.MemberSubset A B) : M.mem B W :=
    (spec B).mpr ⟨bX, s.ultra.upward A B hA (sub B bX) bD ab⟩
  have meet A B (aW : M.mem A W) (bW : M.mem B W) :
      ∃ C, M.mem C W ∧ M.MemberSubset C A ∧ M.MemberSubset C B := by
    obtain ⟨aX, aU⟩ := (spec A).mp aW
    obtain ⟨bX, bU⟩ := (spec B).mp bW
    obtain_dep ⟨P, pX, p⟩ := cl.exists_l k .diff aX bX aX
    obtain_dep ⟨C, cX, c⟩ := cl.exists_l k .diff aX pX aX
    have inter x : M.mem x C ↔ M.mem x A ∧ M.mem x B := by
      have notB : M.mem x P ↔ M.mem x A ∧ ¬ M.mem x B := p x
      rw [c x]
      change (M.mem x A ∧ ¬ M.mem x P) ↔ _
      rw [notB]
      exact ⟨fun ⟨ha, hn⟩ => ⟨ha, Classical.byContradiction fun hb => hn ⟨ha, hb⟩⟩,
        fun ⟨ha, hb⟩ => ⟨ha, fun h => h.2 hb⟩⟩
    obtain_dep ⟨E, eU, ea, eb⟩ := s.ultra.base.meet A B aU bU
    exact ⟨C, positive eU cX (fun x hx => s.ultra.base.bounds A aU x ((inter x).mp hx).1)
        (fun x hx => (inter x).mpr ⟨ea x hx, eb x hx⟩),
      fun x hx => ((inter x).mp hx).1, fun x hx => ((inter x).mp hx).2⟩
  have ultra : FilterZF.Sf_ultra_d X D W := by
    refine ⟨⟨fun A ha => s.ultra.base.bounds A ((spec A).mp ha).2,
      (spec D).mpr ⟨dX, s.ultra.base.top⟩, meet⟩,
      fun A ha => s.ultra.proper A ((spec A).mp ha).2,
      fun A _ ha hb bd ab => positive ((spec A).mp ha).2 hb bd ab, ?_⟩
    intro A B aX ad bX comp
    exact (s.ultra.decides A B (sub A aX) ad (sub B bX) comp).imp
      (fun ha => (spec A).mpr ⟨aX, ha⟩) (fun hb => (spec B).mpr ⟨bX, hb⟩)
  refine ⟨⟨a, oa, ja_value_trace_l K oa lev cut⟩, s.ordinal, dX, ultra, ?_, ?_⟩
  · intro A f aW fX fn reg
    obtain_dep ⟨y, E, yd, eU, ey⟩ := s.normal A f ((spec A).mp aW).2 (sub f fX) (fn.mono_target_l sub) reg
    obtain_dep ⟨B, bX, bf⟩ := cl.exists_l k .fiber fX (tx D dX y yd) fX
    exact ⟨y, B, yd, positive eU bX (fun i hi => (fn.bound_l ((bf i).mp hi)).1)
      (fun i hi => (bf i).mpr (ey i hi)), fun i => (bf i).mp⟩
  · intro x hx
    obtain_dep ⟨E, eU, tail⟩ := s.tails x hx
    have xX := tx D dX x hx
    obtain_dep ⟨a, aX, ha⟩ := rd_insert_closed_l k cl xX xX
    obtain_dep ⟨B, bX, hb⟩ := cl.exists_l k .diff dX aX dX
    have eb i (hi : M.mem i E) : M.mem i B := by
      refine (hb i).mpr ⟨s.ultra.base.bounds E eU i hi, ?_⟩
      intro ia
      rcases (ha i).mp ia with ix | e
      · exact KP.mem_irrefl_d k i ((s.ordinal.mem (s.ultra.base.bounds E eU i hi)).transitive x (tail i hi) i ix)
      · exact KP.mem_irrefl_d k x (e ▸ tail i hi)
    refine ⟨B, positive eU bX (fun i hi => ((hb i).mp hi).1) eb, ?_⟩
    intro i hi
    obtain ⟨id, no⟩ := (hb i).mp hi
    rcases s.ordinal.compare_eq_l Z.1 hx id with e | lt | gt
    · exact (no ((ha i).mpr (.inr e.symm))).elim
    · exact lt
    · exact (no ((ha i).mpr (.inl gt))).elim

/-- 两个实际阶段间的初段包含由恒等图给出有界初等嵌入。 -/
theorem dj_initial_embedding_l (Z : M.Models ZF) {D X W Y U c A R d B S : M.Domain}
    (init : Dj_initial_d X W Y U) (dX : M.mem D X)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X W c A R)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y U d B S) :
    let k := ZF.modelsKP Z
    ∃ j, Spred_s0map_d (kp_pair_l k) c R d S j sx.2.1 sy.2.1 ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ x = y) ∧ Rd_entry_d D D j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, b, oa, _, le, hx, hy, cut⟩ := init
  have sub := ja_value_mono_l K le hx hy
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  obtain_dep ⟨j, fn, entries⟩ := fn0_identity_l k X
  have agree x (xx : M.mem x X) : M.mem x A ↔ M.mem x B :=
    ⟨fun h => sy.1.2 x (sub x xx) (cut.1 x (sx.1.1 x h).2).2,
      fun h => sx.1.2 x xx (cut.2 x xx (sy.1.1 x h).2)⟩
  have incl : Ra_fin_map_d k X A Y B j := by
    refine ⟨⟨fn0_function_l k (fn.mono_target_l sub), ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y p xp yp
      exact ((entries x p).mp xp).2.trans ((entries y p).mp yp).2.symm
    · intro x y u v xu yv
      exact ((entries x u).mp xu).2 ▸ ((entries y v).mp yv).2 ▸ Iff.rfl
    · intro x u xu h
      exact ((entries x u).mp xu).2 ▸ h
    · intro x y u v xu yv h
      obtain ⟨xx, rfl⟩ := (entries x u).mp xu
      obtain ⟨_, rfl⟩ := (entries y v).mp yv
      exact ra_cut_iff_l.mpr fun p =>
        ((ra_cut_iff_l.mp h) p).trans (and_congr_right fun px => agree p (tx x xx p px))
    · intro r x y z w u v p q xu yv zp wq h
      exact ((entries x u).mp xu).2 ▸ ((entries y v).mp yv).2 ▸
        ((entries z p).mp zp).2 ▸ ((entries w q).mp wq).2 ▸ h
  have lev : Ra_level_d A X := ⟨a, oa, ja_value_trace_l K oa (ja_value_trace_l K oa hx cut) sx.1⟩
  exact ⟨j, incl.s0_l Z lev ty sx.2 sy.2, entries, (entries D D).mpr ⟨dX, rfl⟩⟩

/-- 可迭代阶段的初段，只要包含同一个临界点，本身就可迭代。 -/
theorem Dj_iterable_d.initial_l (Z : M.Models ZF) {D X W Y U : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) D Y U) (init : Dj_initial_d X W Y U)
    (dX : M.mem D X) : Dj_iterable_d (ZF.modelsKP Z) D X W := by
  have sy := it.stage_l Z
  obtain_dep ⟨a, b, oa, ob, le, hx, hy, cut⟩ := init
  have sub := ja_value_mono_l (ZF.models_kpi_l Z) le hx hy
  have sx := sy.restrict_l Z oa hx sub dX cut
  obtain_dep ⟨c, A, R, src⟩ := dj_stage_model_exists_l Z sx
  obtain_dep ⟨d, B, S, dst⟩ := dj_stage_model_exists_l Z sy
  obtain_dep ⟨j, f, _, dd⟩ := dj_initial_embedding_l Z ⟨a, b, oa, ob, le, hx, hy, cut⟩ dX src dst
  balance [it.pullback_l]

end YesMetaZFC.SetTheory.InnerModel
