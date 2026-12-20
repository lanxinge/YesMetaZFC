import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationLocal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNextDefinition
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationMeasure

/-! # 活动层上的测度量词

先在大层中把小层上的二元测试按第一坐标截到 d，再在纤维全体上取一次谓词迹。
计算只需 d 和小层分别属于大层。特别允许 d 不属于小层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {U b Y W d F R x i y : M.Domain}

theoremₛ ra_pos_delta_l {n} (W F x i : Term n) : (ra_pos_m W F x i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.mem ..)))))

/-- 在给定载体内刻画集合，反向排除载体以外的杂项。 -/
theoremₛ ra_cut_bounded_l {A D} {P : M.Domain → Prop} :
    (M.MemberSubset A D ∧ ∀ i, M.mem i D → (M.mem i A ↔ P i)) ↔
      ∀ i, M.mem i A ↔ M.mem i D ∧ P i :=
  ⟨fun h i => ⟨fun ia => ⟨h.1 i ia,(h.2 i (h.1 i ia)).mp ia⟩,
    fun v => (h.2 i v.1).mpr v.2⟩,fun h => ⟨fun i ia => ((h i).mp ia).1,
      fun i id' => (h i).trans (and_iff_right id')⟩⟩

def Ra_quant_d (d U W F x : M.Domain) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A ↔ M.mem i d ∧ Ra_pos_d W F x i

variable (e : Extensional M) in
set_predicate Ra_quant_bounds_d / ra_quant_m (d U W F x) in M using e satisfies ra_quant_read_l :=
  ⟪∃ A ∈ U, A ⊆ d ∧ ∀ i ∈ d, i ∈ A ↔ Ra_pos_d(W,F,x,i)⟫

theoremₛ ra_quant_delta_l {n} (d U W F x : Term n) : (ra_quant_m d U W F x).IsDelta0 :=
  .existsMem _ (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_pos_delta_l ..))))

theoremₛ ra_quant_sat_l (e : Extensional M) {n} (ρ : Env M n) (d U W F x : Term n) :
    Formula.satisfies ρ (ra_quant_m d U W F x) ↔
      Ra_quant_d (d.eval ρ) (U.eval ρ) (W.eval ρ) (F.eval ρ) (x.eval ρ) :=
  (ra_quant_read_l e ..).trans (exists_congr fun _ => and_congr_right fun _ => ra_cut_bounded_l)

variable (e : Extensional M) in
set_predicate Ra_section_d / ra_section_m (W F x i y) in M using e :=
  ⟪∃ p ∈ W, kpair0_sat_l(p,x,i) ∧ rd_entry0_sat_l(p,y,F)⟫

theoremₛ ra_section_delta_l {n} (W F x i y : Term n) : (ra_section_m W F x i y).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

def Ra_return_d (d U W F x y : M.Domain) : Prop :=
  M.mem y d ∧ ∃ A, M.mem A U ∧ ∀ i, M.mem i A ↔ M.mem i d ∧ Ra_section_d W F x i y

variable (e : Extensional M) in
set_predicate Ra_return_bounds_d / ra_return_m (d U W F x y) in M using e satisfies ra_return_read_l :=
  ⟪y ∈ d ∧ ∃ A ∈ U, A ⊆ d ∧ ∀ i ∈ d, i ∈ A ↔ Ra_section_d(W,F,x,i,y)⟫

theoremₛ ra_return_delta_l {n} (d U W F x y : Term n) : (ra_return_m d U W F x y).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_section_delta_l ..)))))

theoremₛ ra_return_sat_l (e : Extensional M) {n} (ρ : Env M n) (d U W F x y : Term n) :
    Formula.satisfies ρ (ra_return_m d U W F x y) ↔
      Ra_return_d (d.eval ρ) (U.eval ρ) (W.eval ρ) (F.eval ρ) (x.eval ρ) (y.eval ρ) :=
  (ra_return_read_l e ..).trans (and_congr Iff.rfl
    (exists_congr fun _ => and_congr_right fun _ => ra_cut_bounded_l))

namespace Rd_local_d
variable (k : M.Models KP) (h : Rd_local_d W Y)
  (cut : ∀ x, M.mem x Y → ∀ y, Ra_cut_d U x y → M.mem y Y)
  (dw : M.MemberSubset d W)
include k h cut dw

theoremₛ measured_rows_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ j, Rd_enclosed_d Y (ρ.bound j)) {P : M.Domain → M.Domain → Prop}
    (sat : ∀ i p, φ.denote ρ i p ↔ M.mem i d ∧ P p i) :
    ∃ B, M.mem B Y ∧ ∀ p, M.mem p B ↔ M.mem p W ∧
      ∃ A, M.mem A U ∧ ∀ i, M.mem i A ↔ M.mem i d ∧ P p i := by
  obtain_dep ⟨S,sy,rel⟩ := h.table_l k φ ρ par
  obtain_dep ⟨B,by',read⟩ := h.measured_l k cut sy rel
  refine ⟨B,by',fun p => (read p).trans (and_congr_right fun pw =>
    exists_congr fun A => and_congr_right fun _ => forall_congr' fun i => iff_congr Iff.rfl ?_)⟩
  rw [rel.entry_l k,sat]
  exact ⟨fun t => t.2.2,fun t => ⟨dw _ t.1,pw,t⟩⟩

variable (dy : M.mem d Y) (fy : Rd_enclosed_d Y F)
include dy fy

theoremₛ quant_table_l :
    ∃ B, M.mem B Y ∧ ∀ x, M.mem x B ↔ M.mem x W ∧ Ra_quant_d d U W F x := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 2))
      (ra_pos_m (.bound 3) (.bound 4) .newest (.bound 1))
    delta0 := deltaₛ .conj (.mem ..) (ra_pos_delta_l ..) }
  let ρ : Env M 3 := ⟨Fin.cases d (Fin.cases W (fun _ => F)),fun _ => W⟩
  exact h.measured_rows_l k cut dw φ ρ (Fin.cases (h.subset_l k dy dw) (Fin.cases (h.self_l k) (fun _ => fy)))
    (P := Ra_pos_d W F) fun i x => by
      simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ra_pos_sat_l k.1]
      rfl

/-- 一次收集所有等值测试。比较用的 y 也是行标记的一部分。 -/
theoremₛ return_table_l :
    ∃ B, M.mem B Y ∧ M.MemberSubset B W ∧ ∀ ⦃p x y⦄, M.mem p W → KPair_d M p x y →
      (M.mem y d ∧ M.mem p B ↔ Ra_return_d d U W F x y) := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 2))
      (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (ra_section_m (.bound 5) (.bound 6) (.bound 1) (.bound 3) .newest))))
    delta0 := deltaₛ .conj (.mem ..) (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (ra_section_delta_l ..)))) }
  let ρ : Env M 3 := ⟨Fin.cases d (Fin.cases W (fun _ => F)),fun _ => W⟩
  let P p i := ∃ x, M.mem x W ∧ ∃ y, M.mem y W ∧ KPair_d M p x y ∧ Ra_section_d W F x i y
  obtain_dep ⟨B,by',read⟩ := h.measured_rows_l k cut dw φ ρ
    (Fin.cases (h.subset_l k dy dw) (Fin.cases (h.self_l k) (fun _ => fy))) (P := P) (fun i p => by
      simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
        Formula.satisfies_existsMem_iff,kpair0_sat_l k.1,ra_section_sat_l k.1]
      rfl)
  refine ⟨B,by',fun p pb => ((read p).mp pb).1,?_⟩
  intro p x y pw pair
  have row i : P p i ↔ Ra_section_d W F x i y := by
    refine ⟨?_,fun e => ⟨x,(pair.mem_l M h.trans pw).1,y,(pair.mem_l M h.trans pw).2,pair,e⟩⟩
    rintro ⟨_,_,_,_,pair',v⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    exact v
  rw [read,and_iff_right pw]
  exact and_congr_right fun _ => exists_congr fun A => and_congr_right fun _ =>
    forall_congr' fun j => iff_congr Iff.rfl (and_congr Iff.rfl (row j))

end Rd_local_d
end YesMetaZFC.SetTheory.InnerModel
