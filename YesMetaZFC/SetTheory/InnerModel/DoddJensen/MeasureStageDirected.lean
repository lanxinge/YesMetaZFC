import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial

/-! # 同一谓词上的有向并层

每条测度公理只用有限多个载体参数。把这些参数放入同一个有向成员层，
就可在原层取见证，再沿同一谓词的迹把见证放回并层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem dj_stage_directed_l (Z : M.Models ZF) {D Y F U b : M.Domain}
    (ob : M.IsOrdinal b) (lev : Ja_value_d F b Y) (dY : M.mem D Y) (cut : Ra_cut_d F Y U)
    (cover : ∀ x y, M.mem x Y → M.mem y Y → ∃ X W,
      Dj_stage_d D X W ∧ Ra_cut_d F X W ∧ M.MemberSubset X Y ∧ M.mem x X ∧ M.mem y X) :
    Dj_stage_d D Y U := by
  let K := ZF.models_kpi_l Z
  have out {X W A : M.Domain} (c : Ra_cut_d F X W) (sub : M.MemberSubset X Y)
      (ha : M.mem A W) : M.mem A U :=
    cut.2 A (sub A (c.1 A ha).1) (c.1 A ha).2
  have into {X W A : M.Domain} (c : Ra_cut_d F X W) (aX : M.mem A X)
      (ha : M.mem A U) : M.mem A W := c.2 A aX (cut.1 A ha).2
  obtain_dep ⟨X, W, root, trace, sub, _, _⟩ := cover D D dY dY
  have ultra : FilterZF.Sf_ultra_d Y D U := by
    refine ⟨⟨?_, out trace sub root.ultra.base.top, ?_⟩, ?_, ?_, ?_⟩
    · intro A ha
      have aY := (cut.1 A ha).1
      obtain_dep ⟨T, V, st, c, _, aT, _⟩ := cover A A aY aY
      balance [st.ultra.base.bounds, into]
    · intro A B ha hb
      obtain_dep ⟨T, V, st, c, inc, aT, bT⟩ := cover A B (cut.1 A ha).1 (cut.1 B hb).1
      obtain_dep ⟨E, he, ea, eb⟩ := st.ultra.base.meet A B (into c aT ha) (into c bT hb)
      exact ⟨E, out c inc he, ea, eb⟩
    · intro A ha
      have aY := (cut.1 A ha).1
      obtain_dep ⟨T, V, st, c, _, aT, _⟩ := cover A A aY aY
      balance [st.ultra.proper, into]
    · intro A B ha bY bd ab
      obtain_dep ⟨T, V, st, c, inc, aT, bT⟩ := cover A B (cut.1 A ha).1 bY
      balance [out, st.ultra.upward, into]
    · intro A B aY ad bY diff
      obtain_dep ⟨T, V, st, c, inc, aT, bT⟩ := cover A B aY bY
      exact (st.ultra.decides A B aT ad bT diff).imp (out c inc) (out c inc)
  refine ⟨⟨b, ob, ja_value_trace_l K ob lev cut⟩, root.ordinal, dY, ultra, ?_, ?_⟩
  · intro A f ha fy fn reg
    obtain_dep ⟨T, V, st, c, inc, aT, fT⟩ := cover A f (cut.1 A ha).1 fy
    obtain_dep ⟨_, _, levT⟩ := st.level
    have tr := ja_value_trans_l K levT
    have fn' := fn.retarget_l (fun _ _ h => (rd_entry_transitive_l tr fT h).2)
    obtain_dep ⟨y, B, hy, hb, spec⟩ := st.normal A f (into c aT ha) fT fn' reg
    exact ⟨y, B, hy, out c inc hb, spec⟩
  · intro x xd
    obtain_dep ⟨A, ha, all⟩ := root.tails x xd
    exact ⟨A, out trace sub ha, all⟩

/-- 同一谓词上实际可迭代层的非空集，在层号的并处给出前鼠模型。 -/
theorem dj_stage_sup_l (Z : M.Models ZF) {D F I b Y : M.Domain}
    (hne : ∃ a, M.mem a I) (hb : M.IsUnionOf b I) (lev : Ja_value_d F b Y)
    (rows : ∀ a, M.mem a I → M.IsOrdinal a ∧ ∃ X W,
      Ja_value_d F a X ∧ Ra_cut_d F X W ∧ Dj_iterable_d (ZF.modelsKP Z) D X W) :
    ∃ U, Ra_cut_d F Y U ∧ Dj_stage_d D Y U ∧
      (∀ x, M.mem x Y → ∃ a X W, M.mem a I ∧ Ja_value_d F a X ∧ Ra_cut_d F X W ∧
        Dj_iterable_d (ZF.modelsKP Z) D X W ∧ M.mem x X) ∧
      ∀ a X W, M.mem a b → Ja_value_d F a X → Ra_cut_d F X W → M.mem D X →
        Dj_iterable_d (ZF.modelsKP Z) D X W := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have ob := Structure.IsOrdinal.of_union k hb (fun a ha => (rows a ha).1)
  have lift {a X} (ha : M.mem a I) (hx : Ja_value_d F a X) : M.MemberSubset X Y :=
    ja_value_mono_l K (fun t ht => (hb t).mpr ⟨a, ha, ht⟩) hx lev
  obtain_dep ⟨a, ha⟩ := hne
  obtain_dep ⟨_, X, W, hx, _, it⟩ := rows a ha
  have dY := lift ha hx D (it.stage_l Z).index
  have pre x (hx' : M.mem x Y) : ∃ a X W, M.mem a I ∧ Ja_value_d F a X ∧ Ra_cut_d F X W ∧
      Dj_iterable_d k D X W ∧ M.mem x X := by
    obtain_dep ⟨c, cb, C, hC, T, st, xt⟩ := (ja_value_equation_l K lev x).mp hx'
    obtain_dep ⟨a, ha, ca⟩ := (hb c).mp cb
    obtain_dep ⟨_, X, W, hx, cut, it⟩ := rows a ha
    exact ⟨a, X, W, ha, hx, cut, it, (ja_value_equation_l K hx x).mpr ⟨c, ca, C, hC, T, st, xt⟩⟩
  obtain_dep ⟨U, cut⟩ := ra_cut_exists_l k F Y
  have initial a X W (ab : M.mem a b) (hX : Ja_value_d F a X) (cX : Ra_cut_d F X W) (dX : M.mem D X) :
      Dj_iterable_d k D X W := by
    obtain_dep ⟨c, hc, ac⟩ := (hb a).mp ab
    obtain_dep ⟨oc, B, V, hB, cB, it⟩ := rows c hc
    exact it.initial_l Z (dj_initial_of_cut_l Z (oc.mem ac) oc (oc.transitive a ac) hX hB cX cB) dX
  refine ⟨U, cut, dj_stage_directed_l Z ob lev dY cut ?_, pre, initial⟩
  intro x y xY yY
  obtain_dep ⟨a, X, U, ha, hX, cX, u, xx⟩ := pre x xY
  obtain_dep ⟨b, B, V, hb, hB, cB, v, yy⟩ := pre y yY
  have oa := (rows a ha).1
  have ob := (rows b hb).1
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | ab | ba
  · have eq := ja_value_unique_l K hX hB
    exact ⟨B, V, v.stage_l Z, cB, lift hb hB, eq ▸ xx, yy⟩
  · exact ⟨B, V, v.stage_l Z, cB, lift hb hB, ja_value_mono_l K (ob.transitive a ab) hX hB x xx, yy⟩
  · exact ⟨X, U, u.stage_l Z, cX, lift ha hX, xx, ja_value_mono_l K (oa.transitive b ba) hB hX y yy⟩

end YesMetaZFC.SetTheory.InnerModel
