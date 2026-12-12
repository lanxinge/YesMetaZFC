import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 有限列末坐标的谓词截面

把追加关系写成 κ × P 上的集合，先收集它的全部纤维，再在纤维集上取谓词迹。
所得有界方程同时记录每个截面的成员和它是否被谓词接受。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem Ra_fs_append_d.unique_l (e : Extensional M) {n s a t u : M.Domain}
    (h : Ra_fs_append_d n s t a) (g : Ra_fs_append_d n s u a) : t = u := by
  obtain ⟨p, _, hp, _⟩ := h.2
  exact e.eq_of_same_members t u fun x => (h.mem_l hp e x).trans (g.mem_l hp e x).symm

set_predicate Ra_last_row_d / ra_last_row_m (κ A R n s) in M :=
  ⟪∀ a ∈ κ, a ∈ A ↔ ∃ t ∈ R, Ra_fs_append_d(n,s,t,a)⟫

theorem ra_last_row_delta_l {d} (κ A R n s : Term d) : (ra_last_row_m κ A R n s).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.existsMem _ (ra_fs_append_delta_l ..)))

set_predicate Ra_last_table_d / ra_last_table_m (κ n P R W Q B) in M :=
  ⟪B ⊆ P ∧ ∀ s ∈ P, ∃ A ∈ W, A ⊆ κ ∧ Ra_last_row_d(κ,A,R,n,s) ∧ (s ∈ B ↔ A ∈ Q)⟫

theorem ra_last_table_delta_l {d} (κ n P R W Q B : Term d) :
    (ra_last_table_m κ n P R W Q B).IsDelta0 :=
  .conj (.atom ..) <| .forallMem _ <| .existsMem _ <| .conj (.atom ..) <| .conj
    (ra_last_row_delta_l ..) (.iff (.mem ..) (.mem ..))

theorem ja_last_table_l (Z : M.Models ZF) {U α X κ n P R : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d U α X) (hk : M.mem κ X) (hn : M.mem n X)
    (hp : M.mem P X) (hr : M.mem R X) :
    ∃ W Q B, M.mem W X ∧ M.mem Q X ∧ M.mem B X ∧ Ra_cut_d U W Q ∧ Ra_last_table_d κ n P R W Q B := by
  let k := ZF.modelsKP Z
  have cl := ja_value_closed_l (ZF.models_kpi_l Z) oa lev
  obtain_dep ⟨D, hd, prod⟩ := cl.1.exists_l k .prod hk hp hk
  let ρ : Env M 4 := ⟨fun i => [κ,P,R,n].get i, fun _ => κ⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 5)
        (ra_fs_append_m (.bound 7) (.bound 1) .newest (.bound 2)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (ra_fs_append_delta_l ..)))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ a, M.mem a κ ∧ ∃ s, M.mem s P ∧
      KPair_d M p a s ∧ ∃ t, M.mem t R ∧ Ra_fs_append_d n s t a := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l k.1, ra_fs_append_sat_l k.1]
    rfl
  obtain_dep ⟨L, hl, sep⟩ := ja_separation_l Z oa lev hd φ ρ
    (Fin.cases hk (Fin.cases hp (Fin.cases hr (Fin.cases hn (fun i => i.elim0)))))
  have entry a s (hs : M.mem s P) : Rd_entry_d a s L ↔
      M.mem a κ ∧ ∃ t, M.mem t R ∧ Ra_fs_append_d n s t a := by
    constructor
    · rintro ⟨p, tag, pl⟩
      obtain_dep ⟨b, bk, u, _, tag', row⟩ := (sat p).mp ((sep p).mp pl).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨bk, row⟩
    · rintro ⟨ak, row⟩
      obtain_dep ⟨p, tag⟩ := (kp_pair_l k).total a s
      exact ⟨p, tag, (sep p).mpr ⟨(prod p).mpr ⟨a, s, ak, hs, tag⟩,
        (sat p).mpr ⟨a, ak, s, hs, tag, row⟩⟩⟩
  obtain_dep ⟨W, hw, pool⟩ := cl.1.exists_l k .fibers hl hp hl
  obtain_dep ⟨Q, cut⟩ := ra_cut_exists_l k U W
  obtain_dep ⟨B, hb, read⟩ := ja_measured_fibers_l Z oa lev hp hl
  refine ⟨W, Q, B, hw, cl.2 W hw Q cut, hb, cut, fun s hs => ((read s).mp hs).1, ?_⟩
  intro s hs
  obtain_dep ⟨A, fiber⟩ := rd_fiber_exists_l k L s
  have aw := (pool A).mpr ⟨s, hs, fiber⟩
  have row a := (fiber a).trans (entry a s hs)
  refine ⟨A, aw, fun a ha => ((row a).mp ha).1,
    fun a ak => (row a).trans (and_iff_right ak), ?_⟩
  constructor
  · intro sb
    obtain_dep ⟨_, A', au, fiber'⟩ := (read s).mp sb
    have eq := Z.1.eq_of_same_members A' A fun a => (fiber' a).trans (fiber a).symm
    exact cut.2 A aw (eq ▸ au)
  · exact fun aq => (read s).mpr ⟨hs, A, (cut.1 A aq).2, fiber⟩

end YesMetaZFC.SetTheory.InnerModel
