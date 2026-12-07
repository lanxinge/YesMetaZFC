import YesMetaZFC.Model.SetTheory.Game.NodeEmbedding
import YesMetaZFC.Model.SetTheory.Game.Graph
import YesMetaZFC.Model.SetTheory.Types.SubtypeWitness
import YesMetaZFC.Model.SetTheory.Types.ExceedsSyntax

/-! # 类型游戏的一张图恢复

读取游戏中已经构造的原节点、最大序数查询及任意子类型见证。原排列完整保留，
从完整节点、空根和最大序数恢复同一棵树、同一末位及恰好一个新标签。
长度均为内部自然数；不增加标签顺序规则，也不预设实现层高。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "K" => fp_interpretation_l (ZF.models_kpi_l hZF)

theorem tg_one_graph_recovery_l {ω e j k l n U D s t q₁ q₂ r δ S α a B ν u : M.Domain}
    (hω : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e) (hn : M.mem n ω) (hek : M.mem e k)
    (hk : M.SuccessorOf k j) (hl : M.SuccessorOf l k) (hln : M.SuccessorOf n l)
    (nodeQuery : Tg_node_query_d I ω e n l U D s t k q₁) (maxQuery : Tg_max_query_d I ω l n U D q₂)
    (hB : V_d I α B) (hS : M.mem S B) (rS : Rd_entry_d e S r) (rα : Rd_entry_d k α r)
    (ga : Tg_graph_d I j a) (sa : Sg_set_d I e k r a) (rootS : M.mem e S)
    (qn : M.mem q₁ u) (qm : M.mem q₂ u) (witness : Ts_at_d hZF ω δ l r n U D u ν) :
        ∃ A c H r' g z π, V_d I ν A ∧ Smem_d I c A H ∧ Tt_realized_d I ω c A H n r' δ U D u ∧
          M.IsSetBijectionFromTo I π n n ∧
          (∀ i v x, Rd_entry_d v i π → M.mem i l → (Rd_entry_d i x r ↔ Rd_entry_d v x r')) ∧
          M.SuccessorOf ν α ∧ Rd_entry_d e S r' ∧ Rd_entry_d l α r' ∧
          Sg_set_d I e l r' g ∧ Tg_node_d I k S s t g ∧ Rd_entry_d j z g ∧
          ∀ p, M.mem p g ↔ M.mem p a ∨ KPair_d M p j z := by
  have on := hω.members_areOrdinals (ZF.modelsKP hZF) n hn
  have ol := on.mem hln.predecessor_mem
  have hel := ol.transitive k hl.predecessor_mem e hek
  obtain_dep ⟨A, c, H, r', f, h, π, hA, newModel, newType, ff, _, graph, orig, bij, perm⟩ := witness
  have moved i v x (vi : Rd_entry_d v i π) (hi : M.mem i l) : Rd_entry_d i x r ↔ Rd_entry_d v x r' := by
    have hv := bij.1.1.input_mem_of_pairMember vi
    have hin := on.transitive l hln.predecessor_mem i hi
    constructor
    · intro hx
      have fx := (orig i x hi).mp hx
      exact (graph v x).mp ((perm v hv x (ff.output_mem_of_pairMember fx)).mpr ⟨i, hin, vi, fx⟩)
    · intro hx
      obtain_dep ⟨i', _, vi', fx⟩ := (perm v hv x (newType.tuple.bound_l hx).2).mp ((graph v x).mpr hx)
      exact (orig i x hi).mpr (bij.1.1.1.2 v i' i vi' vi ▸ fx)
  have seen i x (hi : M.mem i l) (hx : Rd_entry_d i x r) : ∃ v, M.mem v n ∧ Rd_entry_d v x r' := by
    obtain_dep ⟨v, hv, vi⟩ := bij.2 i (on.transitive l hln.predecessor_mem i hi)
    exact ⟨v, hv, (moved i v x vi hi).mp hx⟩
  obtain_dep ⟨T, _, newRoot⟩ := newType.tuple.2.1 e (on.transitive l hln.predecessor_mem e hel)
  obtain_dep ⟨β, _, newLast⟩ := newType.tuple.2.1 l hln.predecessor_mem
  obtain_dep ⟨g, _, set, node⟩ := (nodeQuery.2 c A H r' δ u T newModel (v_transitive_l I hA) newType newRoot).mp qn
  have hα := v_ordinal_l I hB
  have ne : S ≠ α := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) α
    (ZF.v_ordinal_height_l hZF hB hα (eq ▸ hS))
  obtain_dep ⟨eqT, eqβ, sub⟩ := tg_node_recover_l (ZF.modelsKP hZF).1 (KP.exists_pair (ZF.modelsKP hZF))
    (KP.mem_irrefl_d (ZF.modelsKP hZF)) he hek hln (fn0_function_l (ZF.modelsKP hZF) newType.tuple)
    newRoot newLast set node hα rootS ne ga.1.1 (seen e S hel rS) (seen k α hl.predecessor_mem rα)
    (fun p hp => by
      obtain_dep ⟨i, hi, _, hx⟩ := (sa p).mp hp
      exact seen i p (ol.transitive k hl.predecessor_mem i hi) hx)
  subst T β
  obtain_dep ⟨z, hz, extension⟩ := tg_graph_extend_l (ZF.modelsKP hZF).1 (KP.exists_pair (ZF.modelsKP hZF)) hk ga node.2.2.1 sub
  exact_pack ⟨A, c, H, r', g, z, π, hA, newModel, newType, bij, moved,
    (maxQuery.2 ν A c H r' δ u α hA newModel newType newLast).mp qm, newRoot, newLast, set, node, hz, extension⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 回答查询只使用 ω 的共同基底

空根、严格秩界和末位加二三条原查询先在单一常量域 {ω} 中产生。
因此它们不随回答的较大 κ 型域改变，可沿固定低层搬运全部读取性质。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

section
variable (hKP : M.Models KP)

set_predicate Tg_reply_base_d / tg_reply_base0_m (ω e l n r b h) bound in M using hKP, hKP.1, I satisfies tg_reply_base0_read_l :=
  ⟪∃ U D,
    pair0_sat_l(U, ω, ω) ∧ tt_pool_sat_l(ω, n, U, D) ∧
    Tg_root_query_d(ω, e, n, U, D, r) ∧
    tg_bound_query_sat_l(ω, e, l, n, U, D, b) ∧
    tg_height_query_sat_l(ω, l, n, U, D, h)⟫

end

noncomputable def tg_reply_base_m {d} (ω e l n r b h : Term d) : Formula 1 d :=
  tg_reply_base0_m.bind (fun i => [ω, e, l, n, r, b, h].get i)

theorem tg_reply_base0_closed_l : tg_reply_base0_m.FreeClosed := tg_reply_base0_m_freeClosed

@[simp] theorem tg_reply_base_closed_l {d} (ω e l n r b h : Term d)
    (hw : ω.freeSupport = []) (he : e.freeSupport = []) (hl : l.freeSupport = []) (hn : n.freeSupport = [])
    (hr : r.freeSupport = []) (hb : b.freeSupport = []) (hh : h.freeSupport = []) :
    (tg_reply_base_m ω e l n r b h).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr tg_reply_base0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw, he, hl, hn, hr, hb, hh, fun i => Fin.elim0 i⟩

theorem tg_reply_base_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω e l n r b h : Term d) :
    Formula.satisfies ρ (tg_reply_base_m ω e l n r b h) ↔
      Tg_reply_base_d I (ω.eval ρ) (e.eval ρ) (l.eval ρ) (n.eval ρ) (r.eval ρ) (b.eval ρ) (h.eval ρ) := by
  rw [tg_reply_base_m, Formula.satisfies_bind]
  exact tg_reply_base0_read_l I hKP _

theorem Tg_reply_base_d.scope_l (hKP : M.Models KP) {ω e l n r b h V W : M.Domain}
    (base : Tg_reply_base_d I ω e l n r b h) (pool : Tt_pool_d I ω n V W) (hw : M.mem ω V) :
    Tg_root_query_d I ω e n V W r ∧ Tg_bound_query_d I ω e l n V W b ∧ Tg_height_query_d I ω l n V W h := by
  obtain_dep ⟨U, D, pair, small, root, bound, height⟩ := base
  have sub : M.MemberSubset U V := fun x hx => ((pair x).mp hx).elim
    (fun eq => eq.symm ▸ hw) (fun eq => eq.symm ▸ hw)
  exact ⟨root.scope_l I hKP small pool sub, bound.scope_l I hKP small pool sub, height.scope_l I hKP small pool sub⟩

theorem tg_reply_base_l (hZF : M.Models ZF) {ω e l n : M.Domain} (hω : M.IsOmega ω)
    (he : ∀ x, ¬ M.mem x e) (hen : M.mem e n) (hl : M.mem l n) :
    ∃ r b h, Tg_reply_base_d (kp_pair_l (ZF.modelsKP hZF)) ω e l n r b h := by
  let J := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨U, pair⟩ := KP.exists_pair (ZF.modelsKP hZF) ω ω
  obtain_dep ⟨D, pool⟩ := tt_pool_exists_l J hZF hω n U
  obtain_dep ⟨r, root⟩ := tt_root_query_l hZF hω he hen pool
  obtain_dep ⟨b, bound⟩ := tt_bound_query_l hZF hω hen hl ((pair ω).mpr (Or.inl rfl)) pool
  obtain_dep ⟨h, height⟩ := tt_height_query_l hZF hω hl pool
  exact_pack ⟨r, b, h, U, D, pair, pool, root, bound, height⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 游戏查询的共同低参数基底

五条查询先在仅含 ω、两张有限坐标图和长度的常量域中构造。
基底与当前 κ 无关；同一查询随后延伸到游戏的完整 κ 型域。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Tq_basis_native_d / tq_basis_m (ω s t k U) in M satisfies tq_basis_read_l :=
  ⟪ω ∈ U ∧ s ∈ U ∧ t ∈ U ∧ k ∈ U ∧
    (∀ x ∈ U, std_eq(x, ω) ∨ std_eq(x, s) ∨ std_eq(x, t) ∨ std_eq(x, k))⟫

theorem tq_basis_delta_l {d} (ω s t k U : Term d) : (tq_basis_m ω s t k U).IsDelta0 :=
  .conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..)
    (.forallMem _ (.disj (.atom ..) (.disj (.atom ..) (.disj (.atom ..) (.atom ..))))))))

theorem tq_basis_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω s t k U : Term d) :
    Formula.satisfies ρ (tq_basis_m ω s t k U) ↔
      ∀ x, M.mem x (U.eval ρ) ↔ x = ω.eval ρ ∨ x = s.eval ρ ∨ x = t.eval ρ ∨ x = k.eval ρ := by
  simp (disch := assumption) only [tq_basis_read_l, Tq_basis_native_d]
  exact ⟨fun ⟨hw, hs, ht, hk, sub⟩ x => ⟨sub x, fun h =>
    h.elim (fun eq => eq.symm ▸ hw) (fun h => h.elim (fun eq => eq.symm ▸ hs)
      (fun h => h.elim (fun eq => eq.symm ▸ ht) (fun eq => eq.symm ▸ hk)))⟩,
    fun h => ⟨(h _).mpr (Or.inl rfl), (h _).mpr (Or.inr (Or.inl rfl)),
      (h _).mpr (Or.inr (Or.inr (Or.inl rfl))), (h _).mpr (Or.inr (Or.inr (Or.inr rfl))), fun x => (h x).mp⟩⟩

section
variable (hKP : M.Models KP)

set_predicate Tg_query_base_d / tg_query_base0_m (ω e l n k s t r m b h q) bound in M using hKP, hKP.1, I satisfies tg_query_base0_read_l :=
  ⟪(∃ U D,
    tq_basis_sat_l(ω, s, t, k, U) ∧ tt_pool_sat_l(ω, n, U, D) ∧
    Tg_root_query_d(ω, e, n, U, D, r) ∧ tg_max_query_sat_l(ω, l, n, U, D, m) ∧
    tg_bound_query_sat_l(ω, e, l, n, U, D, b) ∧ tg_height_query_sat_l(ω, l, n, U, D, h) ∧
    Tg_node_query_d(ω, e, n, l, U, D, s, t, k, q)) ∧
    tg_reply_base_sat_l(ω, e, l, n, r, b, h)⟫

end

noncomputable def tg_query_base_m {d} (ω e l n k s t r m b h q : Term d) : Formula 1 d :=
  tg_query_base0_m.bind (fun i => [ω, e, l, n, k, s, t, r, m, b, h, q].get i)

theorem tg_query_base0_closed_l : tg_query_base0_m.FreeClosed := tg_query_base0_m_freeClosed

@[simp] theorem tg_query_base_closed_l {d} (ω e l n k s t r m b h q : Term d)
    (hω : ω.freeSupport = []) (he : e.freeSupport = []) (hl : l.freeSupport = []) (hn : n.freeSupport = [])
    (hk : k.freeSupport = []) (hs : s.freeSupport = []) (ht : t.freeSupport = []) (hr : r.freeSupport = [])
    (hm : m.freeSupport = []) (hb : b.freeSupport = []) (hh : h.freeSupport = []) (hq : q.freeSupport = []) :
    (tg_query_base_m ω e l n k s t r m b h q).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr tg_query_base0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hω, he, hl, hn, hk, hs, ht, hr, hm, hb, hh, hq, fun i => Fin.elim0 i⟩

theorem tg_query_base_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω e l n k s t r m b h q : Term d) :
    Formula.satisfies ρ (tg_query_base_m ω e l n k s t r m b h q) ↔
      Tg_query_base_d I (ω.eval ρ) (e.eval ρ) (l.eval ρ) (n.eval ρ) (k.eval ρ) (s.eval ρ) (t.eval ρ)
        (r.eval ρ) (m.eval ρ) (b.eval ρ) (h.eval ρ) (q.eval ρ) := by
  rw [tg_query_base_m, Formula.satisfies_bind]
  exact tg_query_base0_read_l I hKP _

variable (hKP₀ : M.Models KP) in
/-- 原游戏行同时保存 k、k+1、k+2 三个内部元数。 -/
set_predicate Tg_query_row_fields_d / tg_query_row0_m (ω e l n k s t r m b h q) bound in M
    using hKP₀, hKP₀.1, I satisfies tg_query_row_read_l :=
  ⟪tg_query_base_sat_l(ω,e,l,n,k,s,t,r,m,b,h,q) ∧
    Formula.satisfies_isSuccessor_iff(l,k) ∧ Formula.satisfies_isSuccessor_iff(n,l)⟫

/-- 空间中的查询行直接给出同一赋值下的十二项基底。 -/
theorem tg_query_row_iff_l {M : Structure} (ρ : Env M 12) :
    Formula.satisfies ρ tg_query_row0_m ↔ Formula.satisfies ρ tg_query_base0_m ∧
      M.SuccessorOf (ρ.bound 2) (ρ.bound 4) ∧ M.SuccessorOf (ρ.bound 3) (ρ.bound 2) := by
  let f (i : Fin 12) : Term 12 := [.bound 0, .bound 1, .bound 2, .bound 3, .bound 4, .bound 5, .bound 6, .bound 7, .bound 8, .bound 9, .bound 10, .bound 11].get i
  have base : Formula.satisfies ρ (tg_query_base0_m.bind f) ↔ Formula.satisfies ρ tg_query_base0_m := by
    apply (Formula.satisfies_bind ρ f tg_query_base0_m).trans
    apply Formula.closed_env_l _ tg_query_base0_closed_l
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))))))) i
  simp only [tg_query_row0_m, Formula.satisfies_conj_iff, tg_query_base_m, Formula.satisfies_isSuccessor_iff]
  exact and_congr base Iff.rfl

theorem tg_query_row0_closed_l : tg_query_row0_m.FreeClosed := tg_query_row0_m_freeClosed

theorem tg_query_row_sat_l (hKP : M.Models KP) (ρ : Env M 12) :
    Formula.satisfies ρ tg_query_row0_m ↔
      Tg_query_base_d I (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6)
        (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11) ∧
      M.SuccessorOf (ρ.bound 2) (ρ.bound 4) ∧ M.SuccessorOf (ρ.bound 3) (ρ.bound 2) :=
  tg_query_row_read_l I hKP ρ

theorem Tg_query_base_d.scope_l (hKP : M.Models KP) {ω e l n k s t r m b h q V W : M.Domain}
    (base : Tg_query_base_d I ω e l n k s t r m b h q) (pool : Tt_pool_d I ω n V W)
    (hw : M.mem ω V) (hs : M.mem s V) (ht : M.mem t V) (hk : M.mem k V) :
    Tg_root_query_d I ω e n V W r ∧ Tg_max_query_d I ω l n V W m ∧
    Tg_bound_query_d I ω e l n V W b ∧ Tg_height_query_d I ω l n V W h ∧ Tg_node_query_d I ω e n l V W s t k q := by
  obtain_dep ⟨U, D, basis, small, root, max, bound, height, node⟩ := base.1
  have sub : M.MemberSubset U V := by
    intro x hx
    rcases (basis x).mp hx with rfl | rfl | rfl | rfl
    exact hw
    exact hs
    exact ht
    exact hk
  exact ⟨root.scope_l I hKP small pool sub, max.scope_l I hKP small pool sub,
    bound.scope_l I hKP small pool sub, height.scope_l I hKP small pool sub, node.scope_l I hKP small pool sub⟩

theorem tg_query_base_l (hZF : M.Models ZF) {ω e l n k s t : M.Domain}
    (hω : M.IsOmega ω) (he : ∀ x, ¬ M.mem x e) (hn : M.mem n ω) (hl : M.mem l n) (hel : M.mem e l) :
    ∃ r m b h q, Tg_query_base_d (kp_pair_l (ZF.modelsKP hZF)) ω e l n k s t r m b h q := by
  let J := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨A, pair⟩ := KP.exists_pair (ZF.modelsKP hZF) ω s
  obtain_dep ⟨B, pair'⟩ := KP.exists_pair (ZF.modelsKP hZF) t k
  obtain_dep ⟨U, union⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A B
  have basis x : M.mem x U ↔ x = ω ∨ x = s ∨ x = t ∨ x = k := by
    simpa only [or_assoc] using (union x).trans (or_congr (pair x) (pair' x))
  obtain_dep ⟨D, pool⟩ := tt_pool_exists_l J hZF hω n U
  have hen := (hω.members_areOrdinals (ZF.modelsKP hZF) n hn).transitive l hl e hel
  obtain_dep ⟨r, b, h, reply⟩ := tg_reply_base_l hZF hω he hen hl
  obtain_dep ⟨root, bound, height⟩ := reply.scope_l J (ZF.modelsKP hZF) pool ((basis ω).mpr (Or.inl rfl))
  obtain_dep ⟨m, max⟩ := tt_max_query_l hZF hω hl pool
  obtain_dep ⟨q, node⟩ := tt_node_query_l hZF hω hn hl hel pool
    ((basis s).mpr (Or.inr (Or.inl rfl))) ((basis t).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((basis k).mpr (Or.inr (Or.inr (Or.inr rfl))))
  exact_pack ⟨r, m, b, h, q, ⟨U, D, basis, pool, root, max, bound, height, node⟩, reply⟩

/-- 查询只受四个低参数的秩控制，与随后使用的 κ 型常量域无关。 -/
theorem Tg_query_base_d.rank_l (hZF : M.Models ZF) {ω e l n k s t r m b h q β Z : M.Domain}
    (base : Tg_query_base_d (kp_pair_l (ZF.modelsKP hZF)) ω e l n k s t r m b h q)
    (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) β Z) (limit : M.IsLimitOrdinal β)
    (hw : M.mem ω Z) (hn : M.mem n ω) (hs : M.mem s Z) (ht : M.mem t Z) (hk : M.mem k Z) :
    M.mem r Z ∧ M.mem m Z ∧ M.mem b Z ∧ M.mem h Z ∧ M.mem q Z := by
  let J := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨U, D, basis, pool, root, max, bound, height, node⟩ := base.1
  obtain_dep ⟨A, hA, pair⟩ := sc_v_pair_l (ZF.modelsKP hZF) limit rank ω s hw hs
  obtain_dep ⟨B, hB, pair'⟩ := sc_v_pair_l (ZF.modelsKP hZF) limit rank t k ht hk
  obtain_dep ⟨W, hW, aw, bw⟩ := v_joint_bound_l J rank hA hB
  have hU : M.mem U Z := v_subset_mem_l J rank hW (fun x hx => by
    rcases (basis x).mp hx with eq | eq | eq | eq
    exact eq.symm ▸ aw ω ((pair ω).mpr (Or.inl rfl))
    exact eq.symm ▸ aw s ((pair s).mpr (Or.inr rfl))
    exact eq.symm ▸ bw t ((pair' t).mpr (Or.inl rfl))
    exact eq.symm ▸ bw k ((pair' k).mpr (Or.inr rfl)))
  have hD := pool.rank_mem_l (ZF.modelsKP hZF) hω rank limit hw hn hU
  have trans := v_transitive_l J rank D hD
  exact ⟨trans r root.1, trans m max.1, trans b bound.1, trans h height.1, trans q node.1⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 一张图恢复的原语言句子

只检查原节点查询、旧图及实际任意排列见证。最大序数查询固定实现高度，
新图恰为旧图并上一个标签对；输出保留排列以及所有旧坐标的对应关系。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- ω,e,j,k,l,n,U,D,s,t；五条查询；旧元组 r、δ、S、α、旧图 a、实现高度 ν、新类型 u。
section
variable (hZF₀ : M.Models ZF)
local_alias "Ik" => kp_pair_l (ZF.modelsKP hZF₀)

set_predicate Tc_recover_seed_fields_d / tc_recover_seed_fields_m (p:22) in M using hZF₀, hZF₀.1, (ZF.modelsKP hZF₀), Ik :=
  ⟪Formula.satisfies_isOmega_iff(p[0]) ∧ Formula.satisfies_isEmpty_iff(p[1]) ∧
      p[5] ∈ p[0] ∧ p[1] ∈ p[3] ∧ Formula.satisfies_isSuccessor_iff(p[3],p[2]) ∧
      Formula.satisfies_isSuccessor_iff(p[4],p[3]) ∧ Formula.satisfies_isSuccessor_iff(p[5],p[4]) ∧
      tg_query_base_sat_l(p[0],p[1],p[4],p[5],p[3],p[8],p[9],p[10],p[11],p[12],p[13],p[14]) ∧
      p[0] ∈ p[6] ∧ p[3] ∈ p[6] ∧ p[8] ∈ p[6] ∧ p[9] ∈ p[6] ∧ tg_bound_raw_sat_l(p[16],p[17],p[18]) ∧
      rd_entry0_sat_l(p[1],p[17],p[15]) ∧ rd_entry0_sat_l(p[3],p[18],p[15]) ∧ tg_graph_sat_l(p[2],p[19]) ∧
      sg_set_sat_l(p[1],p[3],p[15],p[19]) ∧ p[1] ∈ p[17] ∧ p[14] ∈ p[21] ∧ p[11] ∈ p[21] ∧
      ts_at_sat_l(p[0],p[16],p[4],p[15],p[5],p[6],p[7],p[21],p[20])⟫

end

noncomputable def tc_recover_seed0_m : Formula 1 22 := tc_recover_seed_fields_m Term.bound

section
variable (hZF₀ : M.Models ZF)
local_alias "Ik" => kp_pair_l (ZF.modelsKP hZF₀)

set_predicate Tc_recovered_d / tc_recovered_m (ω e j k l n U D s t r δ S α a ν u A c H r' g z π) in M
    using hZF₀, hZF₀.1, (ZF.modelsKP hZF₀), Ik :=
  ⟪v_sat_l(ν,A) ∧ Smem_d(c,A,H) ∧ tt_realized_sat_l(ω,c,A,H,n,r',δ,U,D,u) ∧
    Formula.satisfies_isBijectionFromTo_iff(π,n,n) ∧
    (∀ i v x, rd_entry0_sat_l(v,i,π) → i ∈ l → (rd_entry0_sat_l(i,x,r) ↔ rd_entry0_sat_l(v,x,r'))) ∧
    Formula.satisfies_isSuccessor_iff(ν,α) ∧ rd_entry0_sat_l(e,S,r') ∧ rd_entry0_sat_l(l,α,r') ∧
    sg_set_sat_l(e,l,r',g) ∧ Tg_node_d(k,S,s,t,g) ∧ rd_entry0_sat_l(j,z,g) ∧
    (∀ p, p ∈ g ↔ p ∈ a ∨ kpair0_sat_l(p,j,z))⟫

end

-- 七个新见证占据量词栈顶；其余二十二项原输入及查询原样保留。
noncomputable def tc_recovered0_m : Formula 1 29 := tc_recovered_m
  (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14)
  (.bound 15) (.bound 16) (.bound 22) (.bound 23) (.bound 24) (.bound 25) (.bound 26) (.bound 27)
  (.bound 28) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.bound 0)

theorem tc_recovered0_closed_l : tc_recovered0_m.FreeClosed := by
  simp -implicitDefEqProofs [tc_recovered0_m]

section
variable (hZF₀ : M.Models ZF)
local_alias "Ik" => kp_pair_l (ZF.modelsKP hZF₀)

set_predicate Tc_recover_result_fields_d / tc_recover_result_fields_m (p:22) in M using hZF₀, hZF₀.1, (ZF.modelsKP hZF₀), Ik :=
  ⟪∃ A c H r' g z π,
    Tc_recovered_d(p[0],p[1],p[2],p[3],p[4],p[5],p[6],p[7],p[8],p[9],p[15],p[16],p[17],p[18],
      p[19],p[20],p[21],A,c,H,r',g,z,π)⟫

end

noncomputable def tc_recover_result0_m : Formula 1 22 := tc_recover_result_fields_m Term.bound

theorem tc_recover_seed0_closed_l : tc_recover_seed0_m.FreeClosed :=
  tc_recover_seed_fields_m_freeClosed _ (fun _ => rfl)
theorem tc_recover_result0_closed_l : tc_recover_result0_m.FreeClosed :=
  tc_recover_result_fields_m_freeClosed _ (fun _ => rfl)

noncomputable def tc_recover_m : Formula 1 0 := Formula.forallClosure 22 (.imp tc_recover_seed0_m tc_recover_result0_m)

theorem tc_recover_closed_l : tc_recover_m.FreeClosed :=
  (Definitional.Formula.freeClosed_forallClosure _).mpr ⟨tc_recover_seed0_closed_l, tc_recover_result0_closed_l⟩

theorem tc_recover_true_l (hZF : M.Models ZF) (ε : FreeVarId → M.Domain) :
    Formula.satisfies (⟨Fin.elim0, ε⟩ : Env M 0) tc_recover_m := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  apply (Formula.satisfies_forallClosure_iff ε _).mpr
  intro p
  simp only [tc_recover_seed0_m, tc_recover_seed_fields_m, tc_recover_result0_m, tc_recover_result_fields_m, tc_recovered_m, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff, Formula.satisfies_isEmpty_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_isSuccessor_iff, tg_query_base_sat_l I (ZF.modelsKP hZF),
    tg_bound_raw_sat_l I hZF.1, rd_entry0_sat_l hZF.1, tg_graph_sat_l I hZF.1, sg_set_sat_l I hZF.1,
    ts_at_sat_l hZF, Formula.satisfies_exists_iff, v_sat_l I hZF.1, smem_sat_l I,
    tt_realized_sat_l I (ZF.modelsKP hZF), Formula.satisfies_isBijectionFromTo_iff I hZF.1,
    Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, tg_node_sat_l I hZF.1,
    Formula.satisfies_disj_iff, kpair0_sat_l hZF.1, Definitional.Term.eval_weaken]
  rintro ⟨hw, he, hn, hek, hk, hl, hln, base, hwU, hkU, hsU, htU, ⟨_, _, B, rank, hS⟩,
    first, last, graph, set, root, qn, qm, witness⟩
  have data := witness
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, type, _⟩ := data
  obtain_dep ⟨_, max, _, _, node⟩ := base.scope_l I (ZF.modelsKP hZF) type.pool hwU hsU htU hkU
  exact tg_one_graph_recovery_l hZF hw he hn hek hk hl hln node max rank hS first last graph set root qn qm witness

end YesMetaZFC.SetTheory.LargeCardinal
