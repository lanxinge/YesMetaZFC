import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredRows

/-! # 三种带失败标记的选择图

对给定测试 F，分别计算 Q 判定、低序数读回和按规范序的最小选值。
读回单值只用任意两个正集相交。前两种操作不含对全层的最小化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {U b Y W d F G L p q x i y z : M.Domain}

/-- 已知是 W 上的全函数时，图关系只需在 W 中逐个核对。 -/
theoremₛ ra_graph_bounded_l {P : M.Domain → M.Domain → Prop} :
    (Fn0_d W W G ∧ ∀ x, M.mem x W → ∀ y, M.mem y W → Rd_entry_d x y G → P x y) ↔
    (Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → P x y) :=
  and_congr_right fun fn => ⟨fun h x y xy => h x (fn.bound_l xy).1 y (fn.bound_l xy).2 xy,
    fun h x _ y _ => h x y⟩

private theoremₛ ra_answer_bounded_l {P : M.Domain → M.Domain → Prop} :
    (Fn0_d W W G ∧ ∀ x, M.mem x W → ∀ y, M.mem y W → Rd_entry_d x y G →
      M.MemberSubset y W ∧ ∀ z, M.mem z W → (M.mem z y ↔ P x z)) ↔
    (Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → ∀ z, M.mem z y ↔ M.mem z W ∧ P x z) := by
  refine ra_graph_bounded_l.trans (and_congr_right fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => imp_congr_right fun _ => ra_cut_bounded_l)

theoremₛ ra_win_delta_l {n} (W L F x z : Term n) : (ra_win_m W L F x z).IsDelta0 :=
  .conj (ra_pos_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (ra_pos_delta_l ..))))

section
variable (e : Extensional M)

def Ra_qgraph_d (d U W F G : M.Domain) : Prop :=
  Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → ∀ z, M.mem z y ↔ M.mem z W ∧ z = x ∧ Ra_quant_d d U W F x

set_predicate Ra_qgraph_bounds_d / ra_qgraph_m (d U W F G) in M using e satisfies ra_qgraph_read_l :=
  ⟪Fn0_d(W,W,G) ∧ ∀ x ∈ W, ∀ y ∈ W, rd_entry0_sat_l(x,y,G) →
    y ⊆ W ∧ ∀ z ∈ W, z ∈ y ↔ Formula.satisfies_extensionalEq_iff_eq(z,x) ∧ ra_quant_sat_l(d,U,W,F,x)⟫

theoremₛ ra_qgraph_delta_l {n} (d U W F G : Term n) : (ra_qgraph_m d U W F G).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.conj (.atom ..) (ra_quant_delta_l ..))))))))

include e in
theoremₛ ra_qgraph_sat_l {n} (ρ : Env M n) (d U W F G : Term n) :
    Formula.satisfies ρ (ra_qgraph_m d U W F G) ↔
      Ra_qgraph_d (d.eval ρ) (U.eval ρ) (W.eval ρ) (F.eval ρ) (G.eval ρ) :=
  (ra_qgraph_read_l e ..).trans ra_answer_bounded_l

def Ra_rgraph_d (d U W F G : M.Domain) : Prop :=
  Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → ∀ z, M.mem z y ↔ M.mem z W ∧ Ra_return_d d U W F x z

set_predicate Ra_rgraph_bounds_d / ra_rgraph_m (d U W F G) in M using e satisfies ra_rgraph_read_l :=
  ⟪Fn0_d(W,W,G) ∧ ∀ x ∈ W, ∀ y ∈ W, rd_entry0_sat_l(x,y,G) →
    y ⊆ W ∧ ∀ z ∈ W, z ∈ y ↔ ra_return_sat_l(d,U,W,F,x,z)⟫

theoremₛ ra_rgraph_delta_l {n} (d U W F G : Term n) : (ra_rgraph_m d U W F G).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_return_delta_l ..)))))))

include e in
theoremₛ ra_rgraph_sat_l {n} (ρ : Env M n) (d U W F G : Term n) :
    Formula.satisfies ρ (ra_rgraph_m d U W F G) ↔
      Ra_rgraph_d (d.eval ρ) (U.eval ρ) (W.eval ρ) (F.eval ρ) (G.eval ρ) :=
  (ra_rgraph_read_l e ..).trans ra_answer_bounded_l

def Ra_mgraph_d (W L F G : M.Domain) : Prop :=
  Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → ∀ z, M.mem z y ↔ M.mem z W ∧ Ra_win_d W L F x z

set_predicate Ra_mgraph_bounds_d / ra_mgraph_m (W L F G) in M using e satisfies ra_mgraph_read_l :=
  ⟪Fn0_d(W,W,G) ∧ ∀ x ∈ W, ∀ y ∈ W, rd_entry0_sat_l(x,y,G) →
    y ⊆ W ∧ ∀ z ∈ W, z ∈ y ↔ Ra_win_d(W,L,F,x,z)⟫

theoremₛ ra_mgraph_delta_l {n} (W L F G : Term n) : (ra_mgraph_m W L F G).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_win_delta_l ..)))))))

include e in
theoremₛ ra_mgraph_sat_l {n} (ρ : Env M n) (W L F G : Term n) :
    Formula.satisfies ρ (ra_mgraph_m W L F G) ↔
      Ra_mgraph_d (W.eval ρ) (L.eval ρ) (F.eval ρ) (G.eval ρ) :=
  (ra_mgraph_read_l e ..).trans ra_answer_bounded_l

end

theoremₛ Ra_section_d.read_l (k : M.Models KP) (fn : Fn0_d W W F)
    (pair : KPair_d M p x i) (py : Rd_entry_d p y F) :
    Ra_section_d W F x i z ↔ z = y := by
  refine ⟨?_,fun eq => ⟨p,(fn.bound_l py).1,pair,eq.symm ▸ py⟩⟩
  rintro ⟨_,_,h,v⟩
  obtain rfl := kpair_unique_l M k.1 h pair
  exact (fn0_function_l k fn).1.2 _ _ _ v py

theoremₛ Ra_return_d.unique_l (k : M.Models KP)
    (meet : ∀ A B, M.mem A U → M.mem B U → ∃ i, M.mem i A ∧ M.mem i B) (fn : Fn0_d W W F)
    (a : Ra_return_d d U W F x y) (b : Ra_return_d d U W F x z) : y = z := by
  obtain_dep ⟨_,A,au,sa⟩ := a
  obtain_dep ⟨_,B,bu,sb⟩ := b
  obtain_dep ⟨j,ja,jb⟩ := meet A B au bu
  obtain_dep ⟨_,_,pair,py⟩ := ((sa j).mp ja).2
  exact ((Ra_section_d.read_l k fn pair py).mp ((sb j).mp jb).2).symm

theoremₛ Ra_qgraph_d.read_l (h : Ra_qgraph_d d U W F G) (xy : Rd_entry_d x y G) :
    (∃ z, M.mem z y) ↔ Ra_quant_d d U W F x :=
  ⟨fun ⟨z,zy⟩ => ((h.2 x y xy z).mp zy).2.2,
   fun ok => ⟨x,(h.2 x y xy x).mpr ⟨(h.1.bound_l xy).1,rfl,ok⟩⟩⟩

theoremₛ Ra_mgraph_d.read_l (Z : M.Models ZF)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L W)
    (h : Ra_mgraph_d W L F G) (xy : Rd_entry_d x y G) :
    (∃ z, M.mem z y) ↔ ∃ i, M.mem i W ∧ Ra_pos_d W F x i :=
  (exists_congr (h.2 x y xy)).trans (ra_win_iff_l Z wo)

namespace Rd_local_d
variable (k : M.Models KP) (h : Rd_local_d W Y)
local_alias "I" => kp_pair_l k
include k h

theoremₛ min_graph_l (ly' : Rd_enclosed_d Y L) (wo : M.IsSetCodedWellOrder I L W) (fy : Rd_enclosed_d Y F) :
    ∃ G, M.mem G Y ∧ Ra_mgraph_d W L F G := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_win_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ .conj (ra_pos_delta_l ..) (.forallMem _
      (.imp (rd_entry0_delta_l ..) (.neg (ra_pos_delta_l ..)))) }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases L (fun _ => F)),fun _ => W⟩
  exact h.answers_l k φ ρ (Fin.cases (h.self_l k) (Fin.cases ly' (fun _ => fy)))
    (P := Ra_win_d W L F) (fun _ _ _ _ => readₛ ra_win_sat_l k.1 ..)
    (fun _ _ _ _ => Ra_win_d.unique_l k wo)

variable (cut : ∀ x, M.mem x Y → ∀ y, Ra_cut_d U x y → M.mem y Y)
  (dw : M.MemberSubset d W) (dy : M.mem d Y) (fy : Rd_enclosed_d Y F)
include cut dw dy fy

theoremₛ quant_graph_l : ∃ G, M.mem G Y ∧ Ra_qgraph_d d U W F G := by
  obtain_dep ⟨B,by',read⟩ := h.quant_table_l k cut dw dy fy
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .conj (Formula.extensionalEq (.bound 1) .newest) (.mem .newest (.bound 2))
    delta0 := deltaₛ .conj (.atom ..) (.mem ..) }
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  refine h.answers_l k φ ρ (fun _ => h.subset_l k by' (fun x xb => ((read x).mp xb).1)) (P := fun x z => z = x ∧ Ra_quant_d d U W F x)
    ?_ (fun _ _ _ _ _ _ a b => a.1.trans b.1.symm)
  intro x z xw _
  simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq k.1]
  exact and_congr Iff.rfl ((read x).trans (and_iff_right xw))

theoremₛ return_graph_l
    (meet : ∀ A B, M.mem A U → M.mem B U → ∃ i, M.mem i A ∧ M.mem i B) (fn : Fn0_d W W F) :
    ∃ G, M.mem G Y ∧ Ra_rgraph_d d U W F G := by
  obtain_dep ⟨B,by',bw,read⟩ := h.return_table_l k cut dw dy fy
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 2)) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .conj (.mem ..) (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨Fin.cases d (fun _ => B),fun _ => d⟩
  have be := h.subset_l k by' bw
  refine h.answers_l k φ ρ (Fin.cases (h.subset_l k dy dw) (fun _ => be)) (P := Ra_return_d d U W F)
    ?_ (fun _ _ _ _ _ _ => Ra_return_d.unique_l k meet fn)
  intro x z xw zw
  obtain_dep ⟨p,pw,pair⟩ := h.inner.pair_l k xw zw
  simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l k.1]
  refine (Iff.trans ?_ (read pw pair))
  exact and_congr Iff.rfl ⟨fun ⟨_,h,qb⟩ => kpair_unique_l M k.1 h pair ▸ qb,fun pb => ⟨p,pair,pb⟩⟩

end Rd_local_d
end YesMetaZFC.SetTheory.InnerModel
