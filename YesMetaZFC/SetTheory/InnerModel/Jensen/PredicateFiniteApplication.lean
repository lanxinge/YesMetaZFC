import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSections

/-! # Jensen 层内有限列上的逐点应用

把 f(s) 的函数值在末坐标处求值。若某一行不是指定定义域上的函数，
该行保留原值，从而在整个后继长度空间得到单值全图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private set_predicate Ra_app_value_d / ra_app_value_m (κ W g a x) in M :=
  ⟪(Fn0_d(κ,W,g) ∧ rd_entry0_sat_l(a,x,g)) ∨
    (¬ Fn0_d(κ,W,g) ∧ Formula.satisfies_extensionalEq_iff_eq(x,g))⟫

private theorem ra_app_value_delta_l {d} (κ W g a x : Term d) : (ra_app_value_m κ W g a x).IsDelta0 :=
  .disj (.conj (fn0_delta_l ..) (rd_entry0_delta_l ..)) (.conj (.neg (fn0_delta_l ..)) (.atom ..))

private set_predicate Ra_app_cell_d / ra_app_cell_m (κ n P T W f p) in M :=
  ⟪∃ t ∈ T, ∃ x ∈ W, kpair0_sat_l(p,t,x) ∧ ∃ s ∈ P, ∃ a ∈ κ, ∃ g ∈ W,
    Ra_fs_append_d(n,s,t,a) ∧ rd_entry0_sat_l(s,g,f) ∧ Ra_app_value_d(κ,W,g,a,x)⟫

private theorem ra_app_cell_delta_l {d} (κ n P T W f p : Term d) :
    (ra_app_cell_m κ n P T W f p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .conj (ra_fs_append_delta_l ..) (.conj (rd_entry0_delta_l ..) (ra_app_value_delta_l ..))

set_predicate Ra_app_table_d / ra_app_table_m (κ n P T W f h) in M :=
  ⟪∀ s ∈ P, ∀ t ∈ T, ∀ a ∈ κ, ∀ g ∈ W, ∀ x ∈ W,
    Ra_fs_append_d(n,s,t,a) → rd_entry0_sat_l(s,g,f) → Fn0_d(κ,W,g) →
    rd_entry0_sat_l(a,x,g) → rd_entry0_sat_l(t,x,h)⟫

theorem ra_app_table_delta_l {d} (κ n P T W f h : Term d) : (ra_app_table_m κ n P T W f h).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (ra_fs_append_delta_l ..) <| .imp (rd_entry0_delta_l ..) <|
    .imp (fn0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

/-- 由后继列唯一恢复前缀和末坐标。 -/
theorem Ra_fs_append_d.split_unique_l (k : M.Models KP) {κ n m s u t a b : M.Domain}
    (fs : Fn0_d n κ s) (fu : Fn0_d n κ u) (ft : Fn0_d m κ t)
    (p : Ra_fs_append_d n s t a) (q : Ra_fs_append_d n u t b) : s = u ∧ a = b := by
  refine ⟨fs.ext_l k.1 fu (fun i hi => ?_), (fn0_function_l k ft).1.2 n a b
    ((p.entry_l k.1).mpr (.inr ⟨rfl, rfl⟩)) ((q.entry_l k.1).mpr (.inr ⟨rfl, rfl⟩))⟩
  obtain_dep ⟨x, _, ix⟩ := fs.2.1 i hi
  refine ⟨x, ix, ?_⟩
  exact ((q.entry_l k.1).mp ((p.entry_l k.1).mpr (.inl ix))).elim id
    (fun eq => (KP.mem_irrefl_d k n (eq.1 ▸ hi)).elim)

theorem ja_app_table_l (Z : M.Models ZF) {U α X κ n m P T f : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d U α X) (hk : M.mem κ X) (hn : M.mem n X)
    (hm : M.SuccessorOf m n) (hp : M.mem P X) (ht : M.mem T X)
    (sp : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) P n κ)
    (st : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) T m κ)
    (hf : M.mem f X) (ff : Fn0_d P X f) :
    ∃ W h, M.mem W X ∧ M.TransitiveSet W ∧ M.mem f W ∧ M.mem h X ∧
      Fn0_d T X h ∧ Ra_app_table_d κ n P T W f h := by
  classical
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  obtain_dep ⟨W, hw, tw, fw⟩ := ja_transitive_enclosure_l Z lev hf
  obtain_dep ⟨D, hd, prod⟩ := cl.exists_l k .prod ht hw ht
  let ρ : Env M 6 := ⟨fun i => [κ,n,P,T,W,f].get i, fun _ => κ⟩
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ra_app_cell_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ ra_app_cell_delta_l .. }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Ra_app_cell_d κ n P T W f p := readₛ ra_app_cell_sat_l Z.1 ..
  obtain_dep ⟨h, hx, sep⟩ := ja_separation_l Z oa lev hd φ ρ
    (Fin.cases hk (Fin.cases hn (Fin.cases hp (Fin.cases ht (Fin.cases hw (Fin.cases hf (fun i => i.elim0)))))))
  have put {t x s a g} (tt : M.mem t T) (xw : M.mem x W) (ps : M.mem s P) (ak : M.mem a κ)
      (gw : M.mem g W) (app : Ra_fs_append_d n s t a) (sg : Rd_entry_d s g f)
      (val : Ra_app_value_d κ W g a x) : Rd_entry_d t x h := by
    obtain_dep ⟨p, tag⟩ := (kp_pair_l k).total t x
    exact ⟨p, tag, (sep p).mpr ⟨(prod p).mpr ⟨t, x, tt, xw, tag⟩,
      (sat p).mpr ⟨t, tt, x, xw, tag, s, ps, a, ak, g, gw, app, sg, val⟩⟩⟩
  refine ⟨W, h, hw, tw, fw, hx, ?_, fun s ps t tt a ak g gw x xw app sg fg ax =>
    put tt xw ps ak gw app sg (.inl ⟨fg, ax⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p ph
    obtain_dep ⟨t, x, tt, xw, tag⟩ := (prod p).mp ((sep p).mp ph).1
    exact ⟨t, tt, x, tr W hw x xw, tag⟩
  · intro t tt
    obtain_dep ⟨s, a, fs, ak, app⟩ := ra_fs_append_decomp_l Z hm ((st t).mp tt)
    have ps := (sp s).mpr fs
    obtain_dep ⟨g, gx, sg⟩ := ff.2.1 s ps
    have gw := (rd_entry_transitive_l tw fw sg).2
    by_cases fg : Fn0_d κ W g
    · obtain_dep ⟨x, xw, ax⟩ := fg.2.1 a ak
      exact ⟨x, tr W hw x xw, put tt xw ps ak gw app sg (.inl ⟨fg, ax⟩)⟩
    · exact ⟨g, gx, put tt gw ps ak gw app sg (.inr ⟨fg, rfl⟩)⟩
  · rintro t tt x _ y _ ⟨p, tx, ph⟩ ⟨q, ty, qh⟩
    obtain_dep ⟨t', _, x', _, tx', s, ps, a, _, g, _, app, sg, vx⟩ := (sat p).mp ((sep p).mp ph).2
    obtain_dep ⟨u', _, y', _, ty', u, pu, b, _, g', _, app', ug, vy⟩ := (sat q).mp ((sep q).mp qh).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tx' tx
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M ty' ty
    obtain ⟨rfl, rfl⟩ := app.split_unique_l k (fn0_of_function_l k ((sp s).mp ps))
      (fn0_of_function_l k ((sp u).mp pu)) (fn0_of_function_l k ((st _).mp tt)) app'
    have eq := (fn0_function_l k ff).1.2 s g g' sg ug
    subst g'
    rcases vx with ⟨fg, ax⟩ | ⟨ng, xg⟩ <;> rcases vy with ⟨fg', ay⟩ | ⟨ng', yg⟩
    · exact (fn0_function_l k fg).1.2 a _ _ ax ay
    · exact (ng' fg).elim
    · exact (ng fg').elim
    · exact xg.trans yg.symm

end YesMetaZFC.SetTheory.InnerModel
