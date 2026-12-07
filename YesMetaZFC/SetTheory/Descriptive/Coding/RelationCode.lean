import YesMetaZFC.SetTheory.Ord.Code.Natural
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph
import YesMetaZFC.SetTheory.KP.Natural
import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.Ord.OrderType
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 自然数关系及一般实数的规范二值编码

在规范自然数对代码 k 处，以 k 的后继表示原图含该对，以零表示不含。
实际编码仍是 ω 上的集合函数，且落在已证明被弱见证坍塌固定的二值类中。
解码使用同一原序数配对关系，不携带任选的编号参数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Bc_binary_d (ω b : M.Domain) : Prop := Fn0_d ω ω b ∧
  ∀ n y, Rd_entry_d n y b → (∀ t, ¬ M.mem t y) ∨ M.SuccessorOf y n

/-- 二值码在指定坐标的正位等价决定该坐标的全部图条目。 -/
theorem Bc_binary_d.row_iff_l (kp : M.Models KP) {ω b c i : M.Domain}
    (h : Bc_binary_d ω b) (g : Bc_binary_d ω c)
    (pos : (∃ v, M.SuccessorOf v i ∧ Rd_entry_d i v b) ↔ (∃ v, M.SuccessorOf v i ∧ Rd_entry_d i v c)) :
    ∀ v, Rd_entry_d i v b ↔ Rd_entry_d i v c := by
  have move {b c : M.Domain} (h : Bc_binary_d ω b) (g : Bc_binary_d ω c)
      (pos : (∃ v, M.SuccessorOf v i ∧ Rd_entry_d i v b) ↔ (∃ v, M.SuccessorOf v i ∧ Rd_entry_d i v c))
      {v} (bv : Rd_entry_d i v b) : Rd_entry_d i v c := by
    have f := fn0_function_l kp g.1
    obtain_dep ⟨u,_,cu⟩ := f.2.2 i (h.1.bound_l bv).1
    have eq : v = u := by
      rcases h.2 i v bv with empty | succ
      · rcases g.2 i u cu with empty' | succ'
        · exact kp.1.eq_of_same_members v u fun a => iff_of_false (empty a) (empty' a)
        · obtain_dep ⟨w,step,bw⟩ := pos.mpr ⟨u,succ',cu⟩
          have eq := (fn0_function_l kp h.1).1.2 i w v bw bv
          exact (empty i (eq ▸ step.predecessor_mem)).elim
      · obtain_dep ⟨w,step,cw⟩ := pos.mp ⟨v,succ,bv⟩
        exact (succ.eq kp.1 step).trans (f.1.2 i w u cw cu)
    exact eq.symm ▸ cu
  exact fun _ => ⟨move h g pos,move g h pos.symm⟩

set_predicate Bc_binary_rows_d / bc_binary_m (ω b) in M satisfies bc_binary_read_l :=
  ⟪Fn0_d(ω, ω, b) ∧
    (∀ n ∈ ω, ∀ y ∈ ω, rd_entry0_sat_l(n, y, b) → ((∀ t ∈ y, ⊥) ∨ KP.succ0_sat_l(y, n)))⟫

theorem bc_binary_delta_l {d} (ω b : Term d) : (bc_binary_m ω b).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.disj (.forallMem _ .falsum) (KP.succ0_delta_l ..)))))

theorem bc_binary_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω b : Term d) :
    Formula.satisfies ρ (bc_binary_m ω b) ↔ Bc_binary_d (ω.eval ρ) (b.eval ρ) := by
  rw [bc_binary_read_l hE, Bc_binary_rows_d]
  exact ⟨fun ⟨hf,h⟩ => ⟨hf,fun n y edge => h n (hf.bound_l edge).1 y (hf.bound_l edge).2 edge⟩,
    fun h => ⟨h.1,fun n _ y _ => h.2 n y⟩⟩

noncomputable def Bc_edges_d (J : kpair_convention_l.Interpretation M) (ω b r : M.Domain) : Prop :=
  ∀ n y, Rd_entry_d n y r ↔ M.mem n ω ∧ M.mem y ω ∧ ∃ k, M.mem k ω ∧ ∃ v, M.mem v ω ∧
    Oc_pair_d J n y k ∧ M.SuccessorOf v k ∧ Rd_entry_d k v b

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Bc_read_d / bc_read_m (ω b r) in M using J :=
  ⟪Fn0_d(ω, ω, r) ∧ (∀ n y, rd_entry0_sat_l(n, y, r) ↔ n ∈ ω ∧ y ∈ ω ∧
    (∃ k ∈ ω, ∃ v ∈ ω, oc_pair_sat_l(n, y, k) ∧ KP.succ0_sat_l(v, k) ∧ rd_entry0_sat_l(k, v, b)))⟫

theorem bc_read_unique_l (hKP : M.Models KP) {J : kpair_convention_l.Interpretation M} {ω b r s : M.Domain}
    (h : Bc_read_d J ω b r) (g : Bc_read_d J ω b s) : r = s :=
  (fn0_function_l hKP h.1).1.1.eq_of_pairMember_iff hKP.1 (fn0_function_l hKP g.1).1.1
    (fun n y => (h.2 n y).trans (g.2 n y).symm)

/-- 任意自然数关系都有实际二值编码；不要求它是函数图。 -/
theorem bc_edges_encode_l (hZF : M.Models ZF) {ω r : M.Domain} (hω : M.IsOmega ω)
    (fr : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP hZF)) r ω) :
    ∃ b, Bc_binary_d ω b ∧ Bc_edges_d (kp_pair_l (ZF.modelsKP hZF)) ω b r ∧
      ∀ k, (∃ v, M.SuccessorOf v k ∧ Rd_entry_d k v b) ↔ M.mem k ω ∧
        ∃ i, M.mem i ω ∧ ∃ j, M.mem j ω ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP hZF)) i j k ∧ Rd_entry_d i j r := by
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  obtain_dep ⟨z,hz,hzω⟩ := hω.1.1
  let active k := ∃ n, M.mem n ω ∧ ∃ y, M.mem y ω ∧ Oc_pair_d I n y k ∧ Rd_entry_d n y r
  let ρ : Env M 3 := ⟨fun i => [ω,z,r].get i,fun _ => z⟩
  let χ : Formula 1 5 := set[5] ⟪∃ n ∈ ⌜(.bound 2 : Term 5)⌝ₛ, ∃ y ∈ ⌜(.bound 2 : Term 5)⌝ₛ,
    ⌜(oc_pair_m (𝒞 := kpair_convention_l))⌝ₚ(n,y,⌜(.bound 1 : Term 5)⌝ₛ) ∧
      ⌜rd_entry0_m⌝ₚ(n,y,⌜(.bound 4 : Term 5)⌝ₛ)⟫
  let φ : BinarySchema 3 := {
    code := closedₛ[by simp -implicitDefEqProofs [χ,Definitional.Formula.FreeClosed]] .disj (.conj χ (KP.succ0_m .newest (.bound 1)))
      (.conj (.neg χ) (Formula.extensionalEq .newest (.bound 3))) }
  have sat k v : φ.denote ρ k v ↔ (active k ∧ M.SuccessorOf v k) ∨ (¬ active k ∧ v = z) := by
    simp only [φ,χ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_existsMem_iff,oc_pair_sat_l I hZF.1,rd_entry0_sat_l hZF.1,KP.succ0_sat_l hZF.1,
      Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,Definitional.Term.eval_weaken]
    rfl
  have total k (hk : M.mem k ω) : ∃ v, φ.denote ρ k v := by
    classical
    by_cases yes : active k
    · obtain_dep ⟨v,hv,_⟩ := hω.1.2 k hk
      exact ⟨v,(sat k v).mpr (Or.inl ⟨yes,hv⟩)⟩
    · exact ⟨z,(sat k z).mpr (Or.inr ⟨yes,rfl⟩)⟩
  have unique k v w (hv : φ.denote ρ k v) (hw : φ.denote ρ k w) : v = w := by
    rcases (sat k v).mp hv with ⟨yes,sv⟩ | ⟨no,rfl⟩ <;>
      rcases (sat k w).mp hw with ⟨yes',sw⟩ | ⟨no',rfl⟩
    · exact Structure.SuccessorOf.eq hZF.1 sv sw
    · exact (no' yes).elim
    · exact (no yes').elim
    · rfl
  have bounded k (hk : M.mem k ω) v (hv : φ.denote ρ k v) : M.mem v ω := by
    rcases (sat k v).mp hv with ⟨_,succ⟩ | ⟨_,rfl⟩
    · obtain_dep ⟨s,hs,hsω⟩ := hω.1.2 k hk
      exact Structure.SuccessorOf.eq hZF.1 hs succ ▸ hsω
    · exact hzω
  obtain_dep ⟨b,fb,edges⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := ω) (target := ω)
    total (fun k _ => unique k) (fun k v hk => bounded k hk v)
  have binary : Bc_binary_d ω b := by
    refine ⟨fn0_of_function_l hKP fb,fun k v edge => ?_⟩
    rcases (sat k v).mp ((edges k v).mp edge).2 with ⟨_,succ⟩ | ⟨_,rfl⟩
    · exact Or.inr succ
    · exact Or.inl hz
  refine ⟨b,binary,fun n y => ⟨?_,?_⟩,fun k => ⟨?_,?_⟩⟩
  · intro ny
    obtain_dep ⟨hn,hy⟩ := fr.2 n y ny
    obtain_dep ⟨k,code⟩ := oc_pair_exists_l I hZF (hω.members_areOrdinals hKP n hn) (hω.members_areOrdinals hKP y hy)
    have hk := oc_pair_natural_l I hZF hω hn hy code
    obtain_dep ⟨v,hv,hvω⟩ := hω.1.2 k hk
    exact_pack ⟨hn,hy,k,hk,v,hvω,code,hv,(edges k v).mpr ⟨hk,(sat k v).mpr (Or.inl ⟨⟨n,hn,y,hy,code,ny⟩,hv⟩)⟩⟩
  · rintro ⟨_,_,k,_,v,_,code,succ,edge⟩
    rcases (sat k v).mp ((edges k v).mp edge).2 with ⟨⟨a,_,c,_,code',ac⟩,_⟩ | ⟨_,eq⟩
    · obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I hZF code' code
      exact ac
    · exact (hz k (eq ▸ succ.predecessor_mem)).elim
  · rintro ⟨v,succ,kv⟩
    obtain_dep ⟨kw,h⟩ := (edges k v).mp kv
    refine ⟨kw,?_⟩
    rcases (sat k v).mp h with yes | ⟨_,rfl⟩
    · exact yes.1
    · exact (hz k succ.predecessor_mem).elim
  · rintro ⟨kw,yes⟩
    obtain_dep ⟨v,succ,_⟩ := hω.1.2 k kw
    exact ⟨v,succ,(edges k v).mpr ⟨kw,(sat k v).mpr (.inl ⟨yes,succ⟩)⟩⟩

/-- 全部一般实数共用关系编码构造；函数性保留在原解码证书中。 -/
theorem bc_encode_l (hZF : M.Models ZF) {ω r : M.Domain} (hω : M.IsOmega ω) (fr : Fn0_d ω ω r) :
    ∃ b, Bc_binary_d ω b ∧ Bc_read_d (kp_pair_l (ZF.modelsKP hZF)) ω b r := by
  obtain_dep ⟨b,binary,edges,_⟩ := bc_edges_encode_l hZF hω
    ⟨(fn0_function_l (ZF.modelsKP hZF) fr).1.1,fun _ _ edge => fr.bound_l edge⟩
  exact ⟨b,binary,fr,edges⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 二值解码的有界检查与实际函数构造

从给定自然数对编号图读取二值码。逐行存在唯一性、解码图和全部读取
均为 Δ₀；KP 直接构造实际解码函数。编号图是原规范方块时，读取得到
BinaryCode 中同一实数，不把图的正确性留作未经实现的抽象条件。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Bc_entry_d / bc_entry_m (ω X E b n y) in M :=
  ⟪n ∈ ω ∧ y ∈ ω ∧ (∃ p ∈ X, kpair0_sat_l(p, n, y) ∧ (∃ k ∈ ω, rd_entry0_sat_l(p, k, E) ∧ (∃ v ∈ ω,
    KP.succ0_sat_l(v, k) ∧ rd_entry0_sat_l(k, v, b))))⟫

theorem bc_entry_delta_l {d} (ω X E b n y : Term d) : (bc_entry_m ω X E b n y).IsDelta0 :=
  .conj (.mem _ _) (.conj (.mem _ _) (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (KP.succ0_delta_l ..) (rd_entry0_delta_l ..))))))))

set_predicate Bc_valid_d / bc_valid_m (ω X E b) in M :=
  ⟪∀ n ∈ ω, ∃ y ∈ ω, Bc_entry_d(ω, X, E, b, n, y) ∧ (∀ v ∈ ω, Bc_entry_d(ω, X, E, b, n, v) →
    Formula.satisfies_extensionalEq_iff_eq(v, y))⟫

theorem bc_valid_delta_l {d} (ω X E b : Term d) : (bc_valid_m ω X E b).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (bc_entry_delta_l ..) (.forallMem _ (.imp (bc_entry_delta_l ..) (.atom _ _ _)))))

set_predicate Bc_graph_d / bc_graph_m (ω X E b r) in M :=
  ⟪Fn0_d(ω, ω, r) ∧ (∀ n ∈ ω, ∀ y ∈ ω, (rd_entry0_sat_l(n, y, r) ↔ Bc_entry_d(ω, X, E, b, n, y)))⟫

theorem bc_graph_delta_l {d} (ω X E b r : Term d) : (bc_graph_m ω X E b r).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (bc_entry_delta_l ..))))

theorem Bc_graph_d.valid_l {ω X E b r : M.Domain} (h : Bc_graph_d ω X E b r) : Bc_valid_d ω X E b := by
  intro n hn
  obtain_dep ⟨y,hy,ny⟩ := h.1.2.1 n hn
  exact ⟨y,hy,(h.2 n hn y hy).mp ny,fun v hv nv => h.1.2.2 n hn v hv y hy ((h.2 n hn v hv).mpr nv) ny⟩

theorem Bc_graph_d.unique_l (hE : Extensional M) {ω X E b r s : M.Domain}
    (h : Bc_graph_d ω X E b r) (g : Bc_graph_d ω X E b s) : r = s :=
  h.1.ext_l hE g.1 (fun n hn => by
    obtain_dep ⟨y,hy,ny⟩ := h.1.2.1 n hn
    exact ⟨y,ny,(g.2 n hn y hy).mpr ((h.2 n hn y hy).mp ny)⟩)

/-- 行条件为真时，KP 的有界图构造直接给出实际解码实数。 -/
theorem bc_decode_l (hKP : M.Models KP) {ω X E b : M.Domain} (valid : Bc_valid_d ω X E b) :
    ∃ r, Bc_graph_d ω X E b r := by
  let ρ : Env M 4 := ⟨fun i => [ω,X,E,b].get i,fun _ => ω⟩
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ bc_entry_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ bc_entry_delta_l .. }
  have sat n y : (S1_binary.of_delta0 φ).schema.denote ρ n y ↔ Bc_entry_d ω X E b n y :=
    (S1_binary.of_delta0_sat_l ..).trans (readₛ bc_entry_sat_l hKP.1 ..)
  obtain_dep ⟨r,fr,edge⟩ := s1_function_l hKP (.of_delta0 φ) ρ ω ω
    (fun n hn => (valid n hn).imp fun y hy => (sat n y).mpr hy.2.1)
    (fun n hn y v hy hv => by
      obtain_dep ⟨u,_,_,unique⟩ := valid n hn
      exact (unique y ((sat n y).mp hy).2.1 ((sat n y).mp hy)).trans
        (unique v ((sat n v).mp hv).2.1 ((sat n v).mp hv)).symm)
    (fun n _ y hy => ((sat n y).mp hy).2.1)
  exact ⟨r,fr,fun n hn y _ => (edge n y).trans
    ⟨fun h => (sat n y).mp h.2,fun h => ⟨hn,(sat n y).mpr h⟩⟩⟩

/-- 有界方块读取与原全局规范配对逐项一致。 -/
theorem bc_entry_pair_l (hZF : M.Models ZF) {ω X η E b n y : M.Domain} (square : Oc_square_d ω X η E) :
    Bc_entry_d ω X E b n y ↔ M.mem n ω ∧ M.mem y ω ∧ ∃ k, M.mem k ω ∧ ∃ v, M.mem v ω ∧
      Oc_pair_d (kp_pair_l (ZF.modelsKP hZF)) n y k ∧ M.SuccessorOf v k ∧ Rd_entry_d k v b := by
  constructor
  · rintro ⟨hn,hy,p,hp,pair,k,hk,pk,v,hv,succ,kv⟩
    exact_pack ⟨hn,hy,k,hk,v,hv,((square.codes_l hZF n y k).mpr ⟨p,hp,pair,pk⟩).1,succ,kv⟩
  · rintro ⟨hn,hy,k,hk,v,hv,code,succ,kv⟩
    obtain_dep ⟨p,hp,pair⟩ := square.2.1.2 n hn y hy
    obtain_dep ⟨d,_,pd⟩ := square.2.2.2.1.2.1 p hp
    have code' := ((square.codes_l hZF n y d).mpr ⟨p,hp,pair,pd⟩).1
    have eq := oc_pair_unique_l (kp_pair_l (ZF.modelsKP hZF)) hZF code' code
    exact_pack ⟨hn,hy,p,hp,pair,k,hk,eq ▸ pd,v,hv,succ,kv⟩

theorem bc_graph_read_l (hZF : M.Models ZF) {ω X η E b r : M.Domain} (square : Oc_square_d ω X η E) :
    Bc_graph_d ω X E b r ↔ Bc_read_d (kp_pair_l (ZF.modelsKP hZF)) ω b r := by
  constructor
  · intro h
    refine ⟨h.1,fun n y => ⟨fun ny => (bc_entry_pair_l hZF square).mp
      ((h.2 n (h.1.bound_l ny).1 y (h.1.bound_l ny).2).mp ny),fun code => ?_⟩⟩
    exact (h.2 n code.1 y code.2.1).mpr ((bc_entry_pair_l hZF square).mpr code)
  · intro h
    exact ⟨h.1,fun n _ y _ => (h.2 n y).trans (bc_entry_pair_l hZF square).symm⟩

/-- 只要求合法二值读取有实际解码图；这是一条有限句子。 -/
set_predicate Bc_closed_d / bc_closed_m (ω X E) in M :=
  ⟪∀ b, Fn0_d(ω, ω, b) → Bc_valid_d(ω, X, E, b) → (∃ r, Bc_graph_d(ω, X, E, b, r))⟫

end YesMetaZFC.SetTheory.Descriptive

/-! ## 可数良序的单实数编码

在严格关系中加入载体的对角线，再统一作规范二值编码。解码先恢复
完整关系，再由对角线恢复载体并删除对角线；空序及单点序同样适用。
序型始终是背景模型的原序数，不引入外部标准自然数或外部良序。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem bc_edges_decode_l {ω : M.Domain} (hw : M.IsOmega ω) (b : M.Domain) :
    ∃ R, M.IsSetRelationOn I R ω ∧ Bc_edges_d I ω b R := by
  obtain_dep ⟨X,product⟩ := ZF.exists_cartesianProduct hZF I ω ω
  obtain_dep ⟨η,E,square⟩ := oc_square_exists_l hZF (hw.isOrdinal (ZF.modelsKP hZF)) product
  let ρ : Env M 4 := ⟨fun i => [ω,X,E,b].get i,fun _ => ω⟩
  let φ : BinarySchema 4 := { code := closedₛ bc_entry_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  obtain_dep ⟨R,rel,edges⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ ω
  have sat n y : φ.denote ρ n y ↔ Bc_entry_d ω X E b n y := readₛ bc_entry_sat_l hZF.1 ..
  refine ⟨R,rel,fun n y => (edges n y).trans ?_⟩
  exact (and_congr_right fun _ => and_congr_right fun _ => sat n y).trans
    ((Iff.intro (fun h => h.2.2) (fun h => ⟨h.1,h.2.1,h⟩)).trans (bc_entry_pair_l hZF square))

theorem bc_edges_unique_l {ω b R S : M.Domain} (rel : M.IsSetRelation I R) (rel' : M.IsSetRelation I S)
    (read : Bc_edges_d I ω b R) (read' : Bc_edges_d I ω b S) : R = S :=
  rel.eq_of_pairMember_iff hZF.1 rel' (fun i j => (read i j).trans (read' i j).symm)

noncomputable def Wo_read_d (J : kpair_convention_l.Interpretation M) (ω b D R : M.Domain) : Prop :=
  ∃ U, M.IsSetRelationOn J U ω ∧ Bc_edges_d J ω b U ∧
    (∀ i, M.mem i D ↔ Rd_entry_d i i U) ∧ M.IsSetRelation J R ∧
    ∀ i j, Rd_entry_d i j R ↔ M.mem i D ∧ M.mem j D ∧ i ≠ j ∧ Rd_entry_d i j U

theorem wo_decode_l {ω : M.Domain} (hw : M.IsOmega ω) (b : M.Domain) : ∃ D R, Wo_read_d I ω b D R := by
  obtain_dep ⟨U,rel,edges⟩ := bc_edges_decode_l hZF hw b
  let ρ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  let φ : UnarySchema 1 := { code := closedₛ rd_entry0_m .newest .newest (.bound 1) }
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d hZF φ ρ ω
  have diag i : M.mem i D ↔ Rd_entry_d i i U := by
    have sat : φ.denote ρ i ↔ Rd_entry_d i i U := readₛ rd_entry0_sat_l hZF.1 ..
    exact (sep i).trans ((and_congr_right fun _ => sat).trans ⟨And.right,fun h => ⟨(rel.2 i i h).1,h⟩⟩)
  let ψ : BinarySchema 1 := {
    code := closedₛ .conj (Formula.extensionalNe (.bound 1) .newest) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  obtain_dep ⟨R,rr,graph⟩ := ZF.exists_setRelationOn_of_denote hZF I ψ ρ D
  have sat i j : ψ.denote ρ i j ↔ i ≠ j ∧ Rd_entry_d i j U := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.extensionalNe,
      Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,rd_entry0_sat_l hZF.1]
    rfl
  exact_pack ⟨D,R,U,rel,edges,diag,rr.1,fun i j => (graph i j).trans
    (and_congr_right fun _ => and_congr_right fun _ => sat i j)⟩

theorem Wo_read_d.unique_l {ω b D R D' R' : M.Domain}
    (read : Wo_read_d I ω b D R) (read' : Wo_read_d I ω b D' R') : D = D' ∧ R = R' := by
  obtain_dep ⟨U,rel,edges,diag,rr,graph⟩ := read
  obtain_dep ⟨U',rel',edges',diag',rr',graph'⟩ := read'
  have eq := bc_edges_unique_l hZF rel.1 rel'.1 edges edges'
  subst U'
  have eD : D = D' := hZF.1.eq_of_same_members _ _ (fun i => (diag i).trans (diag' i).symm)
  subst D'
  exact ⟨rfl,rr.eq_of_pairMember_iff hZF.1 rr' (fun i j => (graph i j).trans (graph' i j).symm)⟩

/-- 任意内部可数严格关系的载体和边同时进入一个实际二值实数。 -/
theorem wo_encode_l {ω D R : M.Domain} (hw : M.IsOmega ω) (sub : M.MemberSubset D ω)
    (rel : M.IsSetRelationOn I R D) (irrefl : ∀ i, M.mem i D → ¬ Rd_entry_d i i R) :
    ∃ b, Bc_binary_d ω b ∧ Wo_read_d I ω b D R := by
  let ρ : Env M 2 := ⟨fun i => [D,R].get i,fun _ => ω⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 2)) (Formula.extensionalEq (.bound 1) .newest))
      (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  obtain_dep ⟨U,ur,graph⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ ω
  have sat i j : φ.denote ρ i j ↔ (M.mem i D ∧ i = j) ∨ Rd_entry_d i j R := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,rd_entry0_sat_l hZF.1]
    rfl
  have edges i j : Rd_entry_d i j U ↔ (M.mem i D ∧ i = j) ∨ Rd_entry_d i j R := by
    apply (graph i j).trans
    exact ⟨fun h => (sat i j).mp h.2.2,fun h => by
      have hi : M.mem i D := h.elim And.left (fun edge => (rel.2 i j edge).1)
      have hj : M.mem j D := h.elim (fun h => h.2 ▸ h.1) (fun edge => (rel.2 i j edge).2)
      exact ⟨sub i hi,sub j hj,(sat i j).mpr h⟩⟩
  obtain_dep ⟨b,binary,read,_⟩ := bc_edges_encode_l hZF hw ur
  refine_pack ⟨b,binary,U,ur,read,fun i => ?_,rel.1,fun i j => ?_⟩
  · exact ⟨fun hi => (edges i i).mpr (Or.inl ⟨hi,rfl⟩),fun h =>
      ((edges i i).mp h).elim And.left (fun edge => (irrefl i (rel.2 i i edge).1 edge).elim)⟩
  · constructor
    · intro edge
      exact ⟨(rel.2 i j edge).1,(rel.2 i j edge).2,
        fun eq => irrefl i (rel.2 i j edge).1 (eq.symm ▸ edge),(edges i j).mpr (Or.inr edge)⟩
    · rintro ⟨_,_,ne,ij⟩
      exact ((edges i j).mp ij).elim (fun h => (ne h.2).elim) id

noncomputable def Wo_code_d (J : kpair_convention_l.Interpretation M) (ω b β : M.Domain) : Prop :=
  Bc_binary_d ω b ∧ ∃ D R, Wo_read_d J ω b D R ∧
    M.IsSetCodedWellOrder J R D ∧ M.IsWellOrderType J R D β

/-- 实际计数单射先生产原序型的良序副本，再合并载体与边，得到一个吸收实数。 -/
theorem wo_code_exists_l {ω β : M.Domain} (hw : M.IsOmega ω) (hβ : M.IsOrdinal β)
    (count : M.CardinalLessOrEqual I β ω) : ∃ b, Wo_code_d I ω b β := by
  obtain_dep ⟨f,inj⟩ := count
  obtain_dep ⟨D,R,sub,rel,order,type⟩ := ZF.exists_wellOrderRealization_of_ordinalInjection hZF I hβ inj
  obtain_dep ⟨b,binary,read⟩ := wo_encode_l hZF hw sub rel order.linear.2.1.1
  exact_pack ⟨b,binary,D,R,read,order,type⟩

end YesMetaZFC.SetTheory.Descriptive
