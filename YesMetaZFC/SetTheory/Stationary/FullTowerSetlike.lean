import YesMetaZFC.SetTheory.Stationary.FullTowerValue
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

/-! # 原始全塔商的实际有界代表集

固定代表 r。所有属于 [r] 的对象，在共同泛型条件上都可改写为值于 ⋃ran(r)
的地面函数。条件属于实际集合 P，因此这些函数图全落在
𝒫((⋃P)×⋃ran(r)) 这一实际地面集合内。证明不限制整个商的代表值域，亦不先用良基性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)

/-- 固定值域界时，把成员代表在共同条件上的求值收集成实际有界图。 -/
theorem ft_bounded_representative_l {r s : Ft_rep_m I G} {B : M.Domain}
    (bound : ∀ a y x, M.PairMember I a y r.graph → M.mem x y → M.mem x B)
    (member : Ft_mem_d I s r) : ∃ t : Ft_rep_m I G,
      Ft_eq_d I s t ∧ M.IsSetFunctionFromTo I t.graph t.condition B := by
  obtain_dep ⟨q, hq, qs, _, truth⟩ := member
  obtain_dep ⟨Y, hY⟩ := KP.exists_union (ZF.modelsKP hZF) q
  obtain_dep ⟨f, hf, graph⟩ := ft_eval_function_l I hZF
    (fun z hz => by
      obtain_dep ⟨x, _, hx, _, _⟩ := truth z hz
      exact ⟨x, hx⟩)
    (fun z x hz hx => by
      obtain_dep ⟨v, w, hv, ⟨a, _, haw⟩, hvw⟩ := truth z hz
      exact s.eval_unique_l I hZF.1 hv hx ▸ bound a w v haw hvw)
  let t : Ft_rep_m I G := ⟨q, Y, hY, f, hf.1, hf.2.1, hq⟩
  refine ⟨t, ⟨q, hq, qs, ft_le_refl_l hY, fun z hz => ?_⟩, hf⟩
  obtain_dep ⟨x, _, hx, _, _⟩ := truth z hz
  have cap : Sp_inter_d Y z z := fun x =>
    ⟨fun hx => ⟨hx, (hY x).mpr ⟨z, hz, hx⟩⟩, And.left⟩
  exact ⟨x, x, hx, ⟨z, cap, (graph z x).mpr ⟨hz, hx⟩⟩, rfl⟩

include generic in
/-- 一个真实地面集合同时容纳固定商元素全部成员所需的代表图。 -/
theorem ft_predecessor_pool_l (r : Ft_rep_m I G) : ∃ B H,
    (∀ x, M.mem x B ↔ ∃ a y, M.PairMember I a y r.graph ∧ M.mem x y) ∧
    ∀ s : Ft_rep_m I G, Ft_mem_d I s r → ∃ t : Ft_rep_m I G,
      Ft_eq_d I s t ∧ M.mem t.graph H ∧ M.IsSetFunctionFromTo I t.graph t.condition B := by
  obtain_dep ⟨W, range⟩ := ZF.exists_range_of_setFunction hZF I r.function r.domain
  obtain_dep ⟨B, unionB⟩ := KP.exists_union (ZF.modelsKP hZF) W
  obtain_dep ⟨D, unionP⟩ := KP.exists_union (ZF.modelsKP hZF) P
  obtain_dep ⟨C, product⟩ := ZF.exists_cartesianProduct hZF I D B
  obtain_dep ⟨H, power⟩ := ZF.exists_powerSet hZF C
  have read x : M.mem x B ↔ ∃ a y, M.PairMember I a y r.graph ∧ M.mem x y := by
    rw [unionB x]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain_dep ⟨a, edge⟩ := (range y).mp hy
      exact ⟨a, y, edge, hxy⟩
    · rintro ⟨a, y, edge, hxy⟩
      exact ⟨y, (range y).mpr ⟨a, edge⟩, hxy⟩
  refine ⟨B, H, read, fun s member => ?_⟩
  obtain_dep ⟨t, eq, hf⟩ := ft_bounded_representative_l hZF
    (fun a y x edge hxy => (read x).mpr ⟨a, y, edge, hxy⟩) member
  refine ⟨t, eq, (power t.graph).mpr ?_, hf⟩
  intro p hp
  obtain_dep ⟨z, x, code⟩ := hf.1.1 p hp
  have edge : M.PairMember I z x t.graph := ⟨p, code, hp⟩
  exact (product p).mpr ⟨z,
    (unionP z).mpr ⟨t.condition, (generic.proper t.condition t.generic).1,
      hf.input_mem_of_pairMember edge⟩,
    x, hf.output_mem_of_pairMember edge, code⟩

include order generic in
/-- 实际地面图池在原始商中覆盖全部前驱，未调用整个商良基。 -/
theorem ft_setlike_l (q : Ft_raw_m hZF order generic) : ∃ H, ∀ p,
    ft_member_d hZF order generic p q → ∃ t : Ft_rep_m I G,
      M.mem t.graph H ∧ ft_class_l hZF order generic t = p := by
  refine Quotient.inductionOn q (fun r => ?_)
  obtain_dep ⟨_, H, _, cover⟩ := ft_predecessor_pool_l hZF generic r
  refine ⟨H, fun p => ?_⟩
  refine Quotient.inductionOn p (fun s member => ?_)
  obtain_dep ⟨t, eq, ht, _⟩ := cover s member
  exact ⟨t, ht, ((ft_class_eq_l hZF order generic s t).mpr eq).symm⟩

end YesMetaZFC.SetTheory.Stationary
