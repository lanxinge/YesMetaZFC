import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHigh
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! # 在给定定义域上作有界收集即可恢复良基坍塌

只收集当前节点前驱的部分解图。部分解在交叠处相容，故可在层内取并，
再作一次有界分离得到新值。整个论证用背景的关系归纳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A b B X R : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Ra_witness_d / ra_witness_m (B X R a) in M using e :=
  ⟪∃ F ∈ B, Wc_graph_d(X,R,F) ∧ ∃ y, Rd_entry_d(a,y,F)⟫

/-- 只要求对 X 及其层内子集收集见证。 -/
def Ra_collect_d (B X : M.Domain) : Prop :=
  ∀ {D}, M.mem D B → M.MemberSubset D X → ∀ {n} (φ : Delta0BinarySchema n) (ρ : Env M n),
    (∀ i, M.mem (ρ.bound i) B) → (∀ x, M.mem x D → ∃ y, M.mem y B ∧ φ.denote ρ x y) →
      ∃ T, M.mem T B ∧ ∀ x, M.mem x D → ∃ y, M.mem y T ∧ φ.denote ρ x y

namespace Ra_collect_d
variable (oa : M.IsOrdinal b) (lev : Ja_value_d A b B) (h : Ra_collect_d B X)
  (xb : M.mem X B) (rb : M.mem R B) (wf : Wf_rel_d X R)
include Z oa lev h xb rb wf

private theoremₛ merge_l {D} (db : M.mem D B) (sub : M.MemberSubset D X)
    (haveRow : ∀ a, M.mem a D → Ra_witness_d B X R a) :
    ∃ F, M.mem F B ∧ Wc_graph_d X R F ∧ ∀ a, M.mem a D → ∃ y, Rd_entry_d a y F := by
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => X), fun _ => X⟩
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ .conj (wc_graph0_m (.bound 3) (.bound 2) .newest)
      (wc_row_m (.bound 1) .newest)
    delta0 := deltaₛ .conj (wc_graph0_delta_l ..) (wc_row_delta_l ..) }
  have sat a F : φ.denote ρ a F ↔ Wc_graph_d X R F ∧ ∃ y, Rd_entry_d a y F := by
    simp only [schema_read, φ, Formula.satisfies_conj_iff, wc_graph0_sat_l Z.1, wc_row_sat_l Z.1]
    rfl
  obtain_dep ⟨T, tb, cover⟩ := h db sub φ ρ (Fin.cases rb (fun _ => xb))
    (fun a ha => (haveRow a ha).imp fun F q => ⟨q.1, (sat a F).mpr q.2⟩)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ wc_graph0_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ wc_graph0_delta_l .. }
  obtain_dep ⟨P, pb, sep⟩ := ja_separation_l Z oa lev tb ψ ρ (Fin.cases rb (fun _ => xb))
  have read F : M.mem F P ↔ M.mem F T ∧ Wc_graph_d X R F :=
    (sep F).trans (and_congr_right fun _ => readₛ wc_graph0_sat_l Z.1 ..)
  obtain_dep ⟨F, fb, un⟩ := (ja_value_closed_l K oa lev).1.exists_l k .union pb pb pb
  have total := wc_union_l Z.1 (ZF.separates_l Z) wf (fun G gp => ((read G).mp gp).2) un
  refine ⟨F, fb, total, ?_⟩
  intro a ad
  obtain_dep ⟨G, gt, hg⟩ := cover a ad
  obtain_dep ⟨graph, y, ay⟩ := (sat a G).mp hg
  exact ⟨y, (wc_union_entry_l un a y).mpr ⟨G, (read G).mpr ⟨gt, graph⟩, ay⟩⟩

private theoremₛ witness_l : ∀ a, M.mem a X → Ra_witness_d B X R a := by
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases X (fun _ => B)), fun _ => B⟩
  let φ : UnarySchema 3 := ⟨closedₛ ra_witness_m (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat a : φ.denote ρ a ↔ Ra_witness_d B X R a := readₛ ra_witness_sat_l Z.1 ..
  have cl := (ja_value_closed_l K oa lev).1
  intro a ax
  apply (sat a).mp
  refine_balance [wf_rel_ind_l Z]
  intro x xx ih
  apply (sat x).mpr
  let η : Env M 2 := ⟨Fin.cases x (fun _ => R), fun _ => x⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have xb' := ja_value_trans_l K lev X xb x xx
  obtain_dep ⟨D, db, sep⟩ := ja_separation_l Z oa lev xb ψ η (Fin.cases xb' (fun _ => rb))
  have pred t : M.mem t D ↔ M.mem t X ∧ Rd_entry_d t x R :=
    (sep t).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  obtain_dep ⟨F, fb, graph, total⟩ := h.merge_l Z oa lev xb rb wf db
    (fun t ht => ((pred t).mp ht).1) (fun t ht =>
      (sat t).mp (ih t ((pred t).mp ht).1 ((pred t).mp ht).2))
  obtain_dep ⟨V, vb, ran⟩ := cl.exists_l k .range fb fb fb
  let ξ : Env M 4 := ⟨Fin.cases x (Fin.cases F (Fin.cases R (fun _ => X))), fun _ => x⟩
  let χ : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 3)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  obtain_dep ⟨y, yb, val⟩ := ja_separation_l Z oa lev vb χ ξ
    (Fin.cases xb' (Fin.cases fb (Fin.cases rb (fun _ => xb))))
  have read t : χ.toUnarySchema.denote ξ t ↔ ∃ i, M.mem i X ∧ Rd_entry_d i x R ∧ Rd_entry_d i t F := by
    simp only [schema_read, χ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have step : Wc_step_d X R F x y := by
    refine ⟨fun t tx e => total t ((pred t).mpr ⟨tx, e⟩), fun t => ?_⟩
    exact (val t).trans ((and_congr_right fun _ => read t).trans
      ⟨And.right, fun ⟨i, hi, ix, it⟩ => ⟨(ran t).mpr ⟨i, it⟩, i, hi, ix, it⟩⟩)
  obtain_dep ⟨p, pair⟩ := I.total x y
  have pb := cl .opair x y x xb' yb xb' p (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨G, gb, add⟩ := rd_insert_closed_l k cl fb pb
  obtain ⟨gg, xy⟩ := wc_adjoin_l (ZF.separates_l Z) wf k graph xx step pair add
  exact ⟨G, gb, gg, y, xy⟩

theoremₛ collapse_l {T F} (fn : Fn0_d X T F) (graph : Wc_graph_d X R F)
    (onto : ∀ y, M.mem y T → ∃ x, Rd_entry_d x y F) : M.mem T B ∧ M.mem F B := by
  obtain_dep ⟨G, gb, gg, all⟩ := h.merge_l Z oa lev xb rb wf xb (fun _ q => q)
    (h.witness_l Z oa lev xb rb wf)
  have eq {x u v} (xu : Rd_entry_d x u F) (xv : Rd_entry_d x v G) :=
    wc_value_unique_l Z.1 (ZF.separates_l Z) wf ⟨F, graph, xu⟩ ⟨G, gg, xv⟩
  have same : F = G := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pf
      obtain_dep ⟨x, xx, y, _, pair⟩ := fn.1 p pf
      obtain_dep ⟨z, xz⟩ := all x xx
      have yz := eq (x := x) (u := y) ⟨p, pair, pf⟩ xz
      obtain_dep ⟨q, qz, qg⟩ := xz
      have qp : q = p := I.unique qz (yz ▸ pair)
      exact qp ▸ qg
    · intro pg
      obtain_dep ⟨x, y, pair⟩ := gg.1 p pg
      have xy : Rd_entry_d x y G := ⟨p, pair, pg⟩
      obtain_dep ⟨z, _, xz⟩ := fn.2.1 x (gg.2 x y xy).1
      obtain rfl := eq xz xy
      obtain_dep ⟨q, qy, qf⟩ := xz
      exact I.unique qy pair ▸ qf
  have fb : M.mem F B := same.symm ▸ gb
  have cl := (ja_value_closed_l K oa lev).1
  exact ⟨cl .range F F F fb fb fb T (fun y => ⟨onto y, fun ⟨_, xy⟩ => (fn.bound_l xy).2⟩), fb⟩

end Ra_collect_d

section
variable {M : Structure.{u}} {κ A b B X R : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_high_d
variable (ok : M.IsOrdinal κ) (h : Ra_high_d k κ A b B)
  (sm : M.CardinalLessOrEqual I X κ)
include ok h sm

theoremₛ collect_domain_l : Ra_collect_d B X := by
  intro D _ sub n φ ρ _ total
  obtainₛ _, f := ⟪D ↪ X⟫ using I via sub
  obtain_dep ⟨_, g⟩ := sm
  obtain_dep ⟨T, tb, _, cover⟩ := h.collect_l C ok (ZF.exists_compositionInjection Z I f g)
    φ.toBinarySchema ρ total
  exact ⟨T, tb, cover⟩

end Ra_high_d
end

end YesMetaZFC.SetTheory.InnerModel
