import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameStage
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Padding
import YesMetaZFC.SetTheory.LargeCardinal.Game.Subtype
import YesMetaZFC.SetTheory.LargeCardinal.Game.Rank
import YesMetaZFC.Model.SetTheory.Relations.Parity
import YesMetaZFC.Model.SetTheory.Relations.RecordImage

/-! # 偶数枝上的控制与严格延长

三种运行有不同长度的头部，但末尾都是同一份 46 项请求。
沿真实的树边把前 19 个控制坐标送到下一行，历史坐标则严格延长。
若偶数枝良基，在其传递极限中逐行重读请求，便得到同一棵控制树上的
严格延长链。任取一行读出的秩就能排除整条链。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 头部长度为 n 的一次记录。模型列和嵌入列均在原并树中读取。 -/
structure Tg_even_row_d (I : kpair_convention_l.Interpretation M) (n : Nat)
    (ω Q G : M.Domain) (v : Fin (n+46) → M.Domain) : Prop where
  finite : M.mem (v 7) ω
  node : Rd_entry_d (v 7) (v 15) Q
  maps : M.MemberSubset (v 10) G
  model : Smdl_d I (v 15) (v 0) (v 1)
  chart : ∃ w z, Tg_context_d I w (v 0) (v 1) (v 4) (v 5) ∧ Rr_layer_d I ω (v 0) (v 1) w z
  record : Rf_record_d I (v 0) (v 1) tg_issued0_m (v 5) (v 17)
  values : Rf_tuple_d I (v 0) (v 1) (fun b => v (Fin.natAdd n b)) (v 17)

/-- 只保留原运行已经给出的记录和相邻边。严格包含在下一行的原关系中表述。 -/
structure Tg_even_trace_d (I : kpair_convention_l.Interpretation M) (n : Nat)
    (ω D H Q G : M.Domain) : Prop where
  fn : Fn0_d ω D H
  rows : ∀ i s, Rd_entry_d i s H →
    ∃ v : Fin (n+46) → M.Domain, Rt_tuple_d v s ∧ Tg_even_row_d I n ω Q G v
  steps : ∀ i j s t, M.SuccessorOf j i → Rd_entry_d i s H → Rd_entry_d j t H →
    ∃ v w : Fin (n+46) → M.Domain, Rt_tuple_d v s ∧ Rt_tuple_d w t ∧
    ∃ k z, It_map_d (w 10) (v 7) (w 7) k ∧
      (∀ b : Fin 19, Rd_entry_d (v (Fin.natAdd n (b.castAdd 27))) (w (Fin.natAdd n (b.castAdd 27))) k) ∧
      Rd_entry_d (v (Fin.natAdd n 20)) z k ∧ z ≠ w (Fin.natAdd n 20) ∧
      ∀ x, M.mem x (w 0) → Rd_entry_d x z (w 1) → Rd_entry_d x (w (Fin.natAdd n 20)) (w 1)

namespace Tg_even_trace_d
variable {n : Nat} {ω c T D H Q G E B d N W P : M.Domain}

private theorem read_l {I : kpair_convention_l.Interpretation M} (h : Tg_even_trace_d I n ω D H Q G)
    {i s} {v : Fin (n+46) → M.Domain} (hs : Rd_entry_d i s H) (ps : Rt_tuple_d v s) :
    Tg_even_row_d I n ω Q G v := by
  obtain_dep ⟨w, pw, row⟩ := h.rows i s hs
  exact rt_tuple_inj_l pw ps ▸ row

/-- 一次识别两端记录，将同一条有限树边提到并树中。 -/
private theorem step_l {I : kpair_convention_l.Interpretation M} (h : Tg_even_trace_d I n ω D H Q G)
    {i j s t} {v w : Fin (n+46) → M.Domain} (succ : M.SuccessorOf j i)
    (hs : Rd_entry_d i s H) (ps : Rt_tuple_d v s) (ht : Rd_entry_d j t H) (pt : Rt_tuple_d w t) :
    ∃ k z, It_map_d G (v 7) (w 7) k ∧
      (∀ b : Fin 19, Rd_entry_d (v (Fin.natAdd n (b.castAdd 27))) (w (Fin.natAdd n (b.castAdd 27))) k) ∧
      Rd_entry_d (v (Fin.natAdd n 20)) z k ∧ z ≠ w (Fin.natAdd n 20) ∧
      ∀ x, M.mem x (w 0) → Rd_entry_d x z (w 1) → Rd_entry_d x (w (Fin.natAdd n 20)) (w 1) := by
  obtain_dep ⟨v', w', pv, pw, k, z, edge, rest⟩ := h.steps i j s t succ hs ht
  have ev := rt_tuple_inj_l pv ps
  have ew := rt_tuple_inj_l pw pt
  subst v' w'
  obtain_dep ⟨q, pair, p, pp, hp⟩ := edge
  exact ⟨k, z, ⟨q, pair, p, pp, (h.read_l ht pt).maps p hp⟩, rest⟩

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable (h : Tg_even_trace_d I n ω D H Q G) (tree : It_tree_d hZF ω c ω T Q G E)
  (branch : ∀ x, M.mem x B ↔ Tg_even_d (7 : Fin (n+46)) H T x)
  (cone : It_embedding_d I ω B Q G d N W P)

include h tree branch cone in
/-- 每个请求坐标的锥像都形成模型内部的一列。 -/
theorem limit_values_l (b : Fin 46) :
    ∃ F, Fn0_d ω N F ∧ ∀ i x, Rd_entry_d i x F ↔
      Tg_limit_value_d (7 : Fin (n+46)) (Fin.natAdd n b) H P i x := by
  refine_balance [cone.record_values_l, h.fn]
  · intro i s hs
    obtain_dep ⟨v, ps, _⟩ := h.rows i s hs
    exact ⟨v, ps⟩
  · intro i s v hs code
    have row := h.read_l hs code
    exact_pack ⟨v 15, v 0, v 1, row.node, row.model,
      row.values.elim (fun bounds _ => bounds b.succ),
      (branch _).mpr ⟨v, i, s, hs, code, tree.diagram.order.refl _ row.finite⟩⟩

include h tree branch cone in
/-- 锥交换使相邻控制像相等，再在内部沿 ω 传递。 -/
theorem control_const_l (b : Fin 19) :
    ∃ z, M.mem z N ∧ ∀ i x, Tg_limit_value_d (7 : Fin (n+46))
      (Fin.natAdd n (b.castAdd 27)) H P i x → x = z := by
  obtain_dep ⟨F, ff, fs⟩ := h.limit_values_l hZF tree branch cone (b.castAdd 27)
  have step i j x y (succ : M.SuccessorOf j i) (hx : Rd_entry_d i x F) (hy : Rd_entry_d j y F) : x = y := by
    obtain_dep ⟨v, s, r, hs, ps, hr, hx⟩ := (fs i x).mp hx
    obtain_dep ⟨w, t, l, ht, pt, hl, hy⟩ := (fs j y).mp hy
    obtain_dep ⟨k, _, edge, control, _⟩ := h.step_l succ hs ps ht pt
    have row := h.read_l hs ps
    have elem := cone.elementary (v 7) r (v 15) (v 0) (v 1) hr row.node row.model
    exact elem.1.1.1.2 _ x y hx (cone.commute (v 7) (w 7) k r l edge hr hl _ _ y (control b) hy)
  obtain_dep ⟨z, hz, all⟩ := it_constant_values_l (ZF.modelsKP hZF) tree.omega ff step
  exact ⟨z, hz, fun i x hx => all i x ((fs i x).mpr hx)⟩

include h tree cone in
/-- 将一行的完整请求沿锥腿送入传递目标。第 20 项是位置，第 18 项是控制树。
在同一份记录中读取隶属和秩，源模型无需传递。 -/
private theorem image_l {κ K R x i : M.Domain}
    (target : Smem_d I d N W) (source : Ep_source_d I ω κ K N W)
    (same : ∀ i y, Tg_limit_value_d (7 : Fin (n+46)) (Fin.natAdd n (18 : Fin 46)) H P i y → y = R)
    (hx : Tg_limit_value_d (7 : Fin (n+46)) (Fin.natAdd n (20 : Fin 46)) H P i x) :
    M.mem x R ∧ ∃ Ω A α J, Cg_rank_d Ω A R α J := by
  obtain_dep ⟨v, s, j, hs, ps, hj, hx⟩ := hx
  have row := h.read_l hs ps
  have map := cone.elementary (v 7) j (v 15) (v 0) (v 1) hj row.node row.model
  have ext : Rf_ext_d I (v 0) (v 1) := by
    obtain_dep ⟨Y, S, _, _, _, model, src, _⟩ := (tree.sources (v 7) (v 15) row.node).objects
    obtain_dep ⟨eqY, eqS⟩ := smdl_unique_l I model row.model
    subst Y S
    exact src.ext
  obtain_dep ⟨w, z, ctx, numbers⟩ := row.chart
  have hw := tree.omega
  have nt := source.transitive
  have number := numbers.omega_image_mem_l I hZF hw ext row.model target nt map
  obtain_dep ⟨_, C, _, imageC, context⟩ := ctx.map_l hZF hw row.model target.1 map number.1
  let nc : Nonempty {x // M.mem x C} := ⟨⟨ω, context.omega_l source.code⟩⟩
  have fs := (context.read_l hZF source).1
  let N₀ := smdl_structure_l I (R := W) target.1.2.1
  let C₀ : N₀.Domain := ⟨C, context.member⟩
  let nd : Nonempty {x : N₀.Domain // N₀.mem x C₀} :=
    ⟨⟨⟨ω, source.omega_mem⟩, (target.2 ω C).mpr ⟨source.omega_mem, context.member, context.omega_l source.code⟩⟩⟩
  obtain_dep ⟨_, ρ, _, images, _, _, valid⟩ := map.record_image_l I hZF hw row.model target.1
    (smem_ext_l I target.1 target.2 nt hZF.1) C₀ imageC (target.slice_transitive_l I C₀ fs.transitive)
      nd tg_issued0_m tg_issued0_closed_l row.record row.values
  let θ := target.slice_env_d I C₀ nd nc ρ
  have valid : Formula.satisfies θ tg_issued0_m :=
    (target.slice_formula_l I C₀ (nt C context.member) nd nc tg_issued0_m ρ).mp valid
  have issued := (tg_issued_sat_l (rt_pair_l fs.transitive nc hZF.1 fs.pair)
    (rt_model_ext_l hZF.1 fs.transitive nc) θ).mp valid
  have eqR : (θ.bound 18).val = R := same i _ ⟨v, s, j, hs, ps, hj, images 18⟩
  have eqx : (θ.bound 20).val = x := map.1.1.1.2 _ _ _ (images 20) hx
  obtain_dep ⟨α, J, _, _, rank⟩ := tg_control_rank_l (ZF.modelsKP hZF) fs.transitive nc _ issued.control
  rw [← eqx, ← eqR]
  exact ⟨issued.position, _, _, α, J, rank⟩

include h tree cone in
/-- 先用锥交换确定旧历史的像，再把原关系中的真包含搬到传递目标。 -/
private theorem proper_l {i j x y : M.Domain} (target : Smem_d I d N W) (nt : M.TransitiveSet N)
    (succ : M.SuccessorOf j i)
    (hx : Tg_limit_value_d (7 : Fin (n+46)) (Fin.natAdd n (20 : Fin 46)) H P i x)
    (hy : Tg_limit_value_d (7 : Fin (n+46)) (Fin.natAdd n (20 : Fin 46)) H P j y) :
    M.MemberSubset x y ∧ x ≠ y := by
  obtain_dep ⟨v, s, r, hs, ps, hr, hx⟩ := hx
  obtain_dep ⟨w, t, l, ht, pt, hl, hy⟩ := hy
  have old := h.read_l hs ps
  have row := h.read_l ht pt
  obtain_dep ⟨k, z, edge, _, hz, ne, sub⟩ := h.step_l succ hs ps ht pt
  have between := tree.diagram.elementary (v 7) (w 7) k (v 15) (v 0) (v 1) (w 15) (w 0) (w 1)
    edge old.node row.node old.model row.model
  have left := cone.elementary (v 7) r (v 15) (v 0) (v 1) hr old.node old.model
  have leg := cone.elementary (w 7) l (w 15) (w 0) (w 1) hl row.node row.model
  obtain_dep ⟨x', _, hz'⟩ := leg.1.1.2.2 z (between.1.1.output_mem_of_pairMember hz)
  have eq := left.1.1.1.2 _ x' x (cone.commute (v 7) (w 7) k r l edge hr hl _ z x' hz hz') hx
  have image : Rd_entry_d z x l := eq ▸ hz'
  refine ⟨?_, fun e => ne (leg.1.2 z _ y (e ▸ image) hy)⟩
  let V := smdl_structure_l I (R := w 1) row.model.2.1
  let a : V.Domain := ⟨z, leg.1.1.input_mem_of_pairMember image⟩
  let b : V.Domain := ⟨w (Fin.natAdd n (20 : Fin 46)), leg.1.1.input_mem_of_pairMember hy⟩
  let ξ : Env V 2 := ⟨Fin.cases b (fun _ => a), fun _ => a⟩
  let ψ : Formula 1 2 := Formula.subset (.bound 1) .newest
  have valid : Formula.satisfies ξ ψ := (Formula.satisfies_subset_iff ..).mpr
    (fun v hv => sub v.val v.property hv)
  have raw := (rr_truth_native_l I row.model.2.1 ψ (by simp -implicitDefEqProofs [ψ]) ξ.bound).mpr valid
  have moved : Rr_truth_d I N W ψ (Fin.cases y (fun _ : Fin 1 => x)) :=
    raw.map_l I hZF tree.omega row.model target.1 leg (by simp -implicitDefEqProofs [ψ])
      (Fin.cases hy (fun _ => image))
  exact (Formula.satisfies_subset_iff (⟨Fin.cases y (fun _ => x), fun _ => x⟩ : Env M 2) (.bound 1) .newest).mp
    ((rr_truth_mem_l I nt target ψ (.atom ..) (Fin.cases y (fun _ => x))).mp moved).2

include h tree branch in
/-- 良基坍塌会把同一控制树的严格延长链送成序数下降链。 -/
theorem illfounded_l : ¬ It_wf_branch_d hZF ω ω T Q G B := by
  intro wf
  have hw := tree.omega
  obtain_dep ⟨_, _, _, _, ext⟩ := it_wf_branch_extend_l hZF tree (hw.isLimitOrdinal (ZF.modelsKP hZF)) wf
  obtain_dep ⟨_, _, _, _, _, _, d, N, W, P, _, _, _, target, nt, cone, nodes, _⟩ := ext.limit
  obtain_dep ⟨N', W', K, target', source⟩ :=
    (ext.tree.sources ω d ((nodes ω d).mpr (Or.inr ⟨rfl, rfl⟩))).mem_l hZF ⟨N, W, target, nt⟩
  obtain_dep ⟨eqN, eqW⟩ := smdl_unique_l I target'.1 target.1
  subst N' W'
  have legs := cone.toIt_embedding_d
  obtain_dep ⟨R, _, same⟩ := h.control_const_l hZF tree branch legs 18
  obtain_dep ⟨F, ff, fs⟩ := h.limit_values_l hZF tree branch legs 20
  have read i x (hx : Rd_entry_d i x F) :=
    h.image_l hZF tree legs target source same ((fs i x).mp hx)
  have fn : Fn0_d ω R F := ff.retarget_l (fun i x hx => (read i x hx).1)
  obtain_dep ⟨e, _, he⟩ := hw.1.1
  obtain_dep ⟨x, _, hx⟩ := ff.2.1 e he
  obtain_dep ⟨_, _, α, J, rank⟩ := (read e x hx).2
  obtainₛ L, lf, ls := ⟪J ∘ F⟫ via (fn0_function_l (ZF.modelsKP hZF) fn), (fn0_function_l (ZF.modelsKP hZF) rank.function)
  obtain_dep ⟨E, wf, edges⟩ := wf_membership_l hZF α
  refine_balance [wf_no_desc_l, fn0_of_function_l]
  intro i j a b succ ha hb
  obtain_dep ⟨_, x, hx, xa⟩ := (ls i a).mp ha
  obtain_dep ⟨_, y, hy, yb⟩ := (ls j b).mp hb
  have step := h.proper_l hZF tree legs target nt succ ((fs i x).mp hx) ((fs j y).mp hy)
  exact (edges b a).mpr ⟨lf.output_mem_of_pairMember hb, lf.output_mem_of_pairMember ha,
    rank.proper x y a b xa yb step.1 step.2⟩

include h tree branch in
/-- 由同一枝的实际直接极限及上面的反证得到不良基见证。 -/
theorem limit_l (b : It_branch_d ω T B) : It_ill_branch_d hZF ω ω T Q G B := by
  obtain_dep ⟨e, _, he⟩ := tree.omega.1.1
  obtain_dep ⟨i, hi, _⟩ := b.cofinal e he
  obtain_dep ⟨L, V, p, J, R, q, d, N, W, order, system, elementary, limit, model⟩ :=
    it_branch_data_l hZF tree.omega tree.diagram b ⟨i, hi⟩
  exact ⟨b, L, V, p, J, R, q, d, N, W, order, system, elementary, limit, model,
    fun wf => h.illfounded_l hZF tree branch
      ⟨b, L, V, p, J, R, q, d, N, W, order, system, elementary, limit, model, wf⟩⟩

end Tg_even_trace_d
end YesMetaZFC.SetTheory.LargeCardinal
