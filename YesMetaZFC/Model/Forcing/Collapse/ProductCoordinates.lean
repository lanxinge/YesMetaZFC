import YesMetaZFC.Model.Forcing.Collapse.NameCode
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.Model.Forcing.Order.GlobalDense
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 坍缩条件的逐位置值交换

在两条给定条件共有的位置交换其值，其他字母和位置保持不变。
位置始终不动，因而作用保留初段定义域；全部关系均有模型内公式。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Swap_val_d {α : Type u} (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)

set_predicate existing Swap_val_d / swap_val_m (a b x y) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x, a) ∧ Formula.satisfies_extensionalEq_iff_eq(y, b)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(x, b) ∧ Formula.satisfies_extensionalEq_iff_eq(y, a)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(x, a) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, b) ∧
    Formula.satisfies_extensionalEq_iff_eq(y, x))⟫


set_predicate Fs_val_d / fs_val_m (p q i x y) in M :=
  ⟪(∃ a b, entry_sat_l(i, a, p) ∧ entry_sat_l(i, b, q) ∧ swap_val_sat_l(a, b, x, y)) ∨
    (¬ (∃ a b, entry_sat_l(i, a, p) ∧ entry_sat_l(i, b, q))) ∧ Formula.satisfies_extensionalEq_iff_eq(y, x)⟫


set_predicate Fs_swap_d / fs_swap_m (p q s t) in M :=
  ⟪(∀ v ∈ t, ∃ i y, kpair_sat_l(v, i, y)) ∧ (∀ i y, entry_sat_l(i, y, t) ↔ ∃ x, entry_sat_l(i, x, s) ∧
    fs_val_sat_l(p, q, i, x, y))⟫


theoremₛ Swap_val_d.symm_l {α : Type u} {a b x y : α} (h : Swap_val_d a b x y) : Swap_val_d a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨ha,hb,rfl⟩
  · exact Or.inr (.inl ⟨rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (.inr ⟨ha,hb,rfl⟩)

theoremₛ Swap_val_d.unique_l .. {a b x y z}
    (h) (k : Swap_val_d a b x z) : y = z := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨ha,hb,hy⟩ <;>
    rcases k with ⟨kx,kz⟩ | ⟨kx,kz⟩ | ⟨ka,kb,kz⟩ <;> simp_all

theoremₛ Fs_val_d.symm_l {p q i x y : M.Domain} (h : Fs_val_d p q i x y) : Fs_val_d p q i y x := by
  rcases h with ⟨a,b,ia,ib,h⟩ | ⟨h,rfl⟩
  · exact Or.inl ⟨a,b,ia,ib,h.symm_l⟩
  · exact Or.inr ⟨h,rfl⟩

theoremₛ Fs_val_d.unique_l {p q i x y z}
    (hp : ∀ i a b, Entry_d M i a p → Entry_d M i b p → a = b)
    (hq : ∀ i a b, Entry_d M i a q → Entry_d M i b q → a = b)
    (h) (k : Fs_val_d p q i x z) : y = z := by
  rcases h with ⟨a,b,ia,ib,h⟩ | ⟨h,hy⟩ <;> rcases k with ⟨c,d,ic,id,k⟩ | ⟨k,kz⟩
  · have := hp i a c ia ic; have := hq i b d ib id; subst c d; exact h.unique_l k
  · exact (k ⟨a,b,ia,ib⟩).elim
  · exact (h ⟨c,d,ic,id⟩).elim
  · exact hy.trans kz.symm

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限支撑坍缩乘积的实际坐标块

条件以长度 n 的有限坐标块呈示，每个坐标仍是原字母表上的初段函数。
末尾允许空条件；长度因而可增加而不改变原坐标。这是保留填充的有限支撑呈示。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

structure Fp_at_d (ω A n p : M.Domain) : Prop where
  function : M.IsSetFunction I p
  domain : M.IsDomainOf I n p
  coordinates : ∀ i s, M.PairMember I i s p →
    ∃ κ m, M.PairMember I i κ A ∧ M.mem m ω ∧ M.IsSetFunctionFromTo I s m κ

set_predicate Fp_at_formula_d / fp_at_m (ω A n p) in M using I satisfies fp_at_formula_l :=
  ⟪Formula.satisfies_isFunction_iff(p) ∧ Formula.satisfies_isDomain_iff(n, p) ∧
    (∀ i s, Formula.satisfies_orderedPairMem_iff(i, s, p) →
    ∃ κ m, Formula.satisfies_orderedPairMem_iff(i, κ, A) ∧ m ∈ ω ∧
    Formula.satisfies_isFunctionFromTo_iff(s, m, κ))⟫

set_predicate Fp_le_d / fp_le_m (p q) in M using I :=
  ⟪∀ i s, Formula.satisfies_orderedPairMem_iff(i, s, q) → ∃ t, Formula.satisfies_orderedPairMem_iff(i, t, p) ∧
    s ⊆ t⟫


theoremₛ fp_at_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω A n p : Term d) :
    Formula.satisfies ρ (fp_at_m (𝒞 := 𝒞) ω A n p) ↔
      Fp_at_d I (ω.eval ρ) (A.eval ρ) (n.eval ρ) (p.eval ρ) := by
  simp only [fp_at_m,Formula.satisfies_conj_iff,Formula.satisfies_isFunction_iff I hE,
    Formula.satisfies_isDomain_iff I,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_orderedPairMem_iff I,Formula.satisfies_exists_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_isFunctionFromTo_iff I hE,Definitional.Term.eval_weaken]
  exact ⟨fun ⟨f,dom,c⟩ => ⟨f,dom,c⟩,fun h => ⟨h.function,h.domain,h.coordinates⟩⟩

theoremₛ Fp_le_d.refl_l (p : M.Domain) : Fp_le_d I p p := fun _ s h => ⟨s,h,fun _ hx => hx⟩

theoremₛ Fp_le_d.trans_l {p q r} (h : Fp_le_d I p q) (k : Fp_le_d I q r) : Fp_le_d I p r := by
  intro i s is
  obtain_dep ⟨t,it,st⟩ := k i s is
  obtain_dep ⟨u,iu,tu⟩ := h i t it
  exact ⟨u,iu,fun x hx => tu x (st x hx)⟩

theoremₛ Fp_le_d.domain_l {ω A n m p q} (h)
    (hp : Fp_at_d I ω A n p) (hq : Fp_at_d I ω A m q) : M.MemberSubset m n := by
  intro i hi
  obtain_dep ⟨s,is⟩ := (hq.domain i).mp hi
  balance via [h i s is, hp.domain]

/-- 限制图自然被原条件加强。 -/
private theoremₛ fp_le_of_restriction_l {q p n} (cut : M.IsRestrictionOf I q p n) :
    Fp_le_d I p q :=
  fun _ a ia => ⟨a,((cut.2 _ a).mp ia).2,fun _ h => h⟩

/-- 前缀长度内的加强可沿限制传递。 -/
private theoremₛ fp_restrict_le_l {n p r q} (dom : M.IsDomainOf I n q)
    (cut : M.IsRestrictionOf I r p n) (le : Fp_le_d I p q) : Fp_le_d I r q := by
  intro i a ia
  obtain_dep ⟨b,ib,ab⟩ := le i a ia
  exact ⟨b,(cut.2 i b).mpr ⟨(dom i).mpr ⟨a,ia⟩,ib⟩,ab⟩

/-- 有限支撑坐标块在字母表上界下必落入相应有限列空间。 -/
private theoremₛ fp_at_fseq_block_l {ω A n p Z S}
    (rows : Fseq_space_d I ω Z S) (bound : ∀ i κ, M.PairMember I i κ A → M.MemberSubset κ Z)
    (fp : Fp_at_d I ω A n p) : M.IsSetFunctionFromTo I p n S := by
  refine ⟨fp.function,fp.domain,fun i hi => ?_⟩
  obtain_dep ⟨s,is⟩ := (fp.domain i).mp hi
  obtain_dep ⟨κ,m,ia,hm,row⟩ := fp.coordinates i s is
  refine ⟨s,(rows s).mpr ⟨m,hm,row.1,row.2.1,fun j hj => ?_⟩,is⟩
  obtain_dep ⟨a,ha,ja⟩ := row.2.2 j hj
  exact ⟨a,bound i κ ia a ha,ja⟩

/-- 空集作为零长序列映射到任意目标字母表。 -/
private theoremₛ fp_empty_seq_l {o κ : M.Domain} (empty : ∀ x, ¬ M.mem x o) :
    M.IsSetFunctionFromTo I o o κ :=
  let seq := Structure.IsSequenceOfLength.empty I empty
  ⟨seq.2.1,seq.2.2,fun _ hi => (empty _ hi).elim⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 可变字母表上的实际有限支撑坍缩乘积

全部条件从有限序列包络中分离，关系逐坐标加强。
固定有限长度给出前缀偏序；全乘积条件的限制仍是同一原坐标块。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

structure Fp_product_d (ω A P R : M.Domain) : Prop where
  conditions : ∀ p, M.mem p P ↔ ∃ n, M.mem n ω ∧ Fp_at_d I ω A n p
  order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ Fp_le_d I p q

/-- 固定长度前缀有自己的条件域和关系图，排除值为该条件域自身。 -/
structure Fp_prefix_d (ω A n C S : M.Domain) : Prop where
  conditions : ∀ p, M.mem p C ↔ Fp_at_d I ω A n p
  order : ∀ p q, Entry_d M p q S ↔ M.mem p C ∧ M.mem q C ∧ Fp_le_d I p q

/-- 由逐坐标顺序规格统一导出强迫偏序结构。 -/
private theoremₛ fp_order_of_spec_l {D R : M.Domain}
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p D ∧ M.mem q D ∧ Fp_le_d I p q) :
    Cond_order_d M D R D :=
  ⟨fun p hp => (order p p).mpr ⟨hp,hp,Fp_le_d.refl_l I p⟩,
    fun p _ r hp _ hr pq qr => (order p r).mpr
      ⟨hp,hr,((order p _).mp pq).2.2.trans_l I ((order _ r).mp qr).2.2⟩,
    fun p _ pD => (KP.mem_irrefl_d (ZF.modelsKP hZF) D ((order p D).mp pD).2.1).elim⟩

/-- 同一 ω 中任意两个自然数按包含线性可比。 -/
private theoremₛ omega_linear_subset_l (hZF : M.Models ZF) {ω n m} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.mem m ω) : M.MemberSubset n m ∨ M.MemberSubset m n := by
  rcases (hw.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare n hn m hm with eq | lt | gt
  · exact Or.inl (fun i hi => (eq i).mp hi)
  · exact Or.inl ((hw.members_areOrdinals (ZF.modelsKP hZF) m hm).transitive n lt)
  · exact Or.inr ((hw.members_areOrdinals (ZF.modelsKP hZF) n hn).transitive m gt)

/-- 集合成员排除自反相等。 -/
private theoremₛ fp_ne_mem_l (hZF : M.Models ZF) {p B : M.Domain} (hp : M.mem p B) : p ≠ B :=
  fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) B (eq ▸ hp)

/-- 按定义域分段拼接的图必保持前缀限制。 -/
private theoremₛ fp_join_prefix_l {n q p r} (rel : M.IsSetRelation I q)
    (dom : M.IsDomainOf I n q)
    (entries : ∀ i s, Entry_d M i s r ↔ Entry_d M i s q ∨ (¬ M.mem i n ∧ Entry_d M i s p)) :
    M.IsRestrictionOf I q r n :=
  ⟨rel,fun i s => ⟨fun is => ⟨(dom i).mpr ⟨s,is⟩,(entries i s).mpr (Or.inl is)⟩,
    fun ⟨hi,is⟩ => ((entries i s).mp is).elim id (fun h => (h.1 hi).elim)⟩⟩

theoremₛ Fp_prefix_d.order_l {ω A n C S} (h : Fp_prefix_d hZF ω A n C S) : Cond_order_d M C S C :=
  fp_order_of_spec_l hZF h.order

theoremₛ Fp_product_d.order_l {ω A P R} (h : Fp_product_d hZF ω A P R) : Cond_order_d M P R P :=
  fp_order_of_spec_l hZF h.order

/-- 任意实际字母表列都产生整个有限支撑乘积，而非仅给出条件规格。 -/
theoremₛ fp_product_l {ω A U} (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I A ω U) :
    ∃ P R, Fp_product_d hZF ω A P R := by
  letₛ Z := ⟪⋃U⟫
  obtain_dep ⟨S,rows⟩ := ZF.fseq_space_exists_l I hZF hw Z
  obtain_dep ⟨W,blocks⟩ := ZF.fseq_space_exists_l I hZF hw S
  letₛ P := ⟪p ∈ W | ∃ n ∈ ω, fp_at_sat_l(ω, A, n, p)⟫ using I
  letₛ R := ⟪p, q ∈ P | Fp_le_d(p, q)⟫ using I with rR, relR
  exact ⟨P,R,fun p => (hP p).trans ⟨fun h => h.2,fun ⟨n,hn,h⟩ => ⟨(blocks p).mpr ⟨n,hn,
    fp_at_fseq_block_l I rows (fun _ κ ia x hx => (hZ x).mpr ⟨κ,fa.output_mem_of_pairMember ia,hx⟩) h⟩,
    ⟨n,hn,h⟩⟩⟩,relR⟩

theoremₛ Fp_at_d.restrict_l {ω A n k p} (h : Fp_at_d I ω A n p)
    (sub : M.MemberSubset k n) : ∃ q, M.IsRestrictionOf I q p k ∧ Fp_at_d I ω A k q := by
  letₛ q := ⟪p ↾ k⟫ using I
  exact ⟨q,hq,⟨hq.1,fun i s t is it => h.function.2 i s t ((hq.2 i s).mp is).2 ((hq.2 i t).mp it).2⟩,
    fun i => ⟨fun hi => ((h.domain i).mp (sub i hi)).elim fun s is => ⟨s,(hq.2 i s).mpr ⟨hi,is⟩⟩,
      fun ⟨_,is⟩ => ((hq.2 i _).mp is).1⟩,fun i s is => h.coordinates i s ((hq.2 i s).mp is).2⟩

/-- 固定前缀及其逐坐标关系都是原模型中的实际集合。 -/
theoremₛ Fp_product_d.prefix_l {ω A P R n} (h)
    (hn : M.mem n ω) : ∃ C S, Fp_prefix_d hZF ω A n C S := by
  letₛ C := ⟪q ∈ P | fp_at_sat_l(ω, A, n, q)⟫ using I
  letₛ S := ⟪p, q ∈ C | Fp_le_d(p, q)⟫ using I with rS, relS
  exact ⟨C,S,fun q => (hC q).trans ⟨And.right,fun hq => ⟨(h.conditions q).mpr ⟨n,hn,hq⟩,hq⟩⟩,relS⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 全乘积条件域的统一秩界

所有行都落在同一个有限列空间，所有有限支撑块再落在第二重有限列空间。
只需原字母集的共同包络和极限秩层，不需要不可达性或全乘积名字前提。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Fp_product_d.rank_mem_l {ω A P R δ V B}
    (product : Fp_product_d hZF ω A P R) (hw : M.IsOmega ω)
    (rank : V_d I δ V) (limit : M.IsLimitOrdinal δ) (hω : M.mem ω V) (hB : M.mem B V)
    (bound : ∀ i κ, Entry_d M i κ A → M.MemberSubset κ B) : M.mem P V := by
  obtain_dep ⟨S,rows⟩ := ZF.fseq_space_exists_l I hZF hw B
  have hS := ZF.v_fseq_mem_l I hZF rank limit hw hω hB rows
  obtain_dep ⟨W,blocks⟩ := ZF.fseq_space_exists_l I hZF hw S
  apply v_subset_mem_l I rank (ZF.v_fseq_mem_l I hZF rank limit hw hω hS blocks)
  intro p hp
  obtain_dep ⟨n,hn,block⟩ := (product.conditions p).mp hp
  exact (blocks p).mpr ⟨n,hn,fp_at_fseq_block_l I rows bound block⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限乘积前缀的末坐标分解

追加和分解都产生实际集合图。逐坐标加强恰好分解为旧前缀加强和末坐标加强，
为下一前缀与二元积的实际序同构提供完整数学内容。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_at_d.snoc_l {ω A n m q κ s} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (succ : M.SuccessorOf m n) (fq : Fp_at_d I ω A n q)
    (alphabet : Entry_d M n κ A)
    (fs : ∃ k, M.mem k ω ∧ M.IsSetFunctionFromTo I s k κ) :
    ∃ t, Fp_at_d I ω A m t ∧ Fseq_end_d I ω t q s := by
  letₛ V := ⟪ranₛ(q)⟫ via fq.function, fq.domain
  letₛ W := ⟪V ∪ {s}⟫
  have fn : M.IsSetFunctionFromTo I q n W := ⟨fq.function,fq.domain,fun i hi => by
    obtain_dep ⟨p,ip⟩ := (fq.domain i).mp hi
    exact ⟨p,(hW p).mpr (Or.inl ((hV p).mpr ⟨i,ip⟩)),ip⟩⟩
  obtain_dep ⟨m',t,hm',ft,ending⟩ := ZF.fseq_end_exists_l I hZF hw hn fn ((hW s).mpr (Or.inr rfl))
  have ⟨a,b,last⟩ := ending
  have en := last.prefix_sequence.2.2.2.eq hZF.1 fq.domain
  have em := last.source.2.2.2.eq hZF.1 ft.2.1
  subst b a
  have em := last.length_successor.eq hZF.1 succ
  subst m'
  refine ⟨t,⟨ft.1,ft.2.1,?_⟩,ending⟩
  intro i p ip
  rcases (ending.entries_l I hZF.1 fq.domain i p).mp ip with ip | ⟨rfl,rfl⟩
  · balance [fq.coordinates]
  · balance via [fs]

theoremₛ Fp_at_d.split_l {ω A n m t κ B} (hw hn) (hm : M.mem m ω) (succ)
    (fa : M.IsSetFunction I A) (alphabet)
    (space : Fseq_space_d I ω κ B) (ft : Fp_at_d I ω A m t) :
    ∃ q s, Fp_at_d I ω A n q ∧ M.mem s B ∧ Fseq_end_d I ω t q s := by
  obtain_dep ⟨q,cut,fq⟩ := ft.restrict_l hZF (fun i hi => (succ i).mpr (Or.inl hi))
  obtain_dep ⟨s,ns⟩ := (ft.domain n).mp succ.predecessor_mem
  obtain_dep ⟨κ',k,entry,hk,fs⟩ := ft.coordinates n s ns
  have eq := fa.2 n κ' κ entry alphabet
  subst κ'
  have ord {j} (hj : M.mem j ω) := hw.members_areOrdinals (ZF.modelsKP hZF) j hj
  exact_pack ⟨q,s,fq,(space s).mpr ⟨k,hk,fs⟩,m,n,
    ⟨⟨hm,ord hm,ft.function,ft.domain⟩,hn,succ,⟨hn,ord hn,fq.function,fq.domain⟩,cut,ns⟩⟩

/-- 末项分解上的顺序恰为两个坐标的积顺序。 -/
theoremₛ fp_snoc_order_l {ω n t q s t' q' s'}
    (domain : M.IsDomainOf I n q) (domain' : M.IsDomainOf I n q')
    (end₀ : Fseq_end_d I ω t q s) (end₁ : Fseq_end_d I ω t' q' s') :
    Fp_le_d I t t' ↔ Fp_le_d I q q' ∧ M.MemberSubset s' s := by
  have entries := end₀.entries_l I hZF.1 domain
  have entries' := end₁.entries_l I hZF.1 domain'
  have no : ¬ M.mem n n := KP.mem_irrefl_d (ZF.modelsKP hZF) n
  constructor
  · intro le
    refine ⟨?_,?_⟩
    · intro i a ia
      obtain_dep ⟨b,ib,ab⟩ := le i a ((entries' i a).mpr (Or.inl ia))
      rcases (entries i b).mp ib with ib | ⟨eq,_⟩
      · exact ⟨b,ib,ab⟩
      · exact (no (eq ▸ (domain' i).mpr ⟨a,ia⟩)).elim
    · obtain_dep ⟨b,nb,sb⟩ := le n s' ((entries' n s').mpr (Or.inr ⟨rfl,rfl⟩))
      rcases (entries n b).mp nb with nb | ⟨_,eq⟩
      · exact (no ((domain n).mpr ⟨b,nb⟩)).elim
      · exact eq ▸ sb
  · rintro ⟨le,sub⟩ i a ia
    rcases (entries' i a).mp ia with ia | ⟨ei,ea⟩
    · obtain_dep ⟨b,ib,ab⟩ := le i a ia
      exact ⟨b,(entries i b).mpr (Or.inl ib),ab⟩
    · subst i a
      exact ⟨s,(entries n s).mpr (Or.inr ⟨rfl,rfl⟩),sub⟩

/-- 任意有限前缀都有实际最大条件：每个已列出的坐标取空序列。 -/
theoremₛ Fp_prefix_d.top_l {ω A n C S U} (stage : Fp_prefix_d hZF ω A n C S)
    (hw hn) (fa : M.IsSetFunctionFromTo I A ω U) :
    ∃ b, M.mem b C ∧ ∀ p, M.mem p C → Entry_d M p b S := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  letₛ O := ⟪{o, o}⟫
  letₛ b := ⟪n ↦ o ∈ O⟫ using I via ((hO o).mpr (Or.inl rfl)) with fb, entries
  have typed : Fp_at_d I ω A n b := by
    refine ⟨fb.1,fb.2.1,?_⟩
    intro i s is
    obtain_dep ⟨hi,eq⟩ := (entries i s).mp is
    subst s
    obtain_dep ⟨κ,_,iκ⟩ := fa.2.2 i (hw.transitive (ZF.modelsKP hZF) n hn i hi)
    exact_pack ⟨κ,o,iκ,ho,fp_empty_seq_l I empty⟩
  have hb := (stage.conditions b).mpr typed
  refine ⟨b,hb,fun p hp => (stage.order p b).mpr ⟨hp,hb,?_⟩⟩
  intro i s is
  obtain ⟨hi,rfl⟩ := (entries i s).mp is
  obtain_dep ⟨t,it⟩ := ((stage.conditions p).mp hp).domain i |>.mp hi
  exact ⟨t,it,fun x hx => (empty x hx).elim⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限坐标块的任意前缀替换与补长

按实际函数图替换前 n 个坐标，其余坐标保持原值。构造覆盖全部内部有限长度，
供有限前缀泛型的投影、名字比较和派生实数并集共同使用。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_at_d.splice_l {ω A n m p q} (fp : Fp_at_d I ω A m p)
    (fq : Fp_at_d I ω A n q) (sub : M.MemberSubset n m) :
    ∃ r, Fp_at_d I ω A m r ∧ M.IsRestrictionOf I q r n ∧ Fp_le_d I r q ∧
      ∀ i s, Entry_d M i s r ↔ Entry_d M i s q ∨ (¬ M.mem i n ∧ Entry_d M i s p) := by
  have total i (hi : M.mem i m) :
      ∃ s, (M.mem i n ∧ Entry_d M i s q) ∨ (¬ M.mem i n ∧ Entry_d M i s p) := by
    rcases Classical.em (M.mem i n) with hin | hin
    · obtain_dep ⟨s,is⟩ := (fq.domain i).mp hin; exact ⟨s,Or.inl ⟨hin,is⟩⟩
    · obtain_dep ⟨s,is⟩ := (fp.domain i).mp hi; exact ⟨s,Or.inr ⟨hin,is⟩⟩
  have unique i (_ : M.mem i m) s t
      (hs : (M.mem i n ∧ Entry_d M i s q) ∨ (¬ M.mem i n ∧ Entry_d M i s p))
      (ht : (M.mem i n ∧ Entry_d M i t q) ∨ (¬ M.mem i n ∧ Entry_d M i t p)) : s = t := by
    rcases hs with ⟨hin,is⟩ | ⟨hin,is⟩ <;> rcases ht with ⟨hin',it⟩ | ⟨hin',it⟩ <;>
      first | exact (hin' hin).elim | exact (hin hin').elim | balance [fq.function.2] | balance [fp.function.2]
  letₛ (via [total,unique]) V :=
    ⟪i ∈ m ↦ s | (i ∈ n ∧ Entry_d(i, s, q)) ∨ (i ∉ n ∧ Entry_d(i, s, p))⟫ using I
  letₛ r := ⟪i ∈ m ↦ s ∈ V | (i ∈ n ∧ Entry_d(i, s, q)) ∨ (i ∉ n ∧ Entry_d(i, s, p))⟫
    using I with fn, graph
  case bound => exact fun i s hi hs => (hV s).mpr ⟨i,hi,hs⟩
  have entries i s : Entry_d M i s r ↔ Entry_d M i s q ∨ (¬ M.mem i n ∧ Entry_d M i s p) := by
    apply (graph i s).trans
    exact ⟨fun h => h.2.elim (fun h => Or.inl h.2) Or.inr,fun h => h.elim
      (fun h => ⟨sub i ((fq.domain i).mpr ⟨s,h⟩),Or.inl ⟨(fq.domain i).mpr ⟨s,h⟩,h⟩⟩)
      (fun h => ⟨(fp.domain i).mpr ⟨s,h.2⟩,Or.inr h⟩)⟩
  refine ⟨r,⟨fn.1,fn.2.1,fun i s is => ((entries i s).mp is).elim
    (fq.coordinates i s) (fun h => fp.coordinates i s h.2)⟩,
    fp_join_prefix_l hZF fq.function.1 fq.domain entries,
    fun i s is => ⟨s,(entries i s).mpr (Or.inl is),fun _ h => h⟩,entries⟩

theoremₛ fp_splice_lower_l {n p s q r}
    (cut : M.IsRestrictionOf I s p n) (le : Fp_le_d I q s)
    (entries : ∀ i a, Entry_d M i a r ↔ Entry_d M i a q ∨ (¬ M.mem i n ∧ Entry_d M i a p)) :
    Fp_le_d I r p := by
  intro i a ia
  rcases Classical.em (M.mem i n) with hin | hin
  · obtain_dep ⟨b,ib,sub⟩ := le i a ((cut.2 i a).mpr ⟨hin,ia⟩)
    exact ⟨b,(entries i b).mpr (Or.inl ib),sub⟩
  · exact ⟨a,(entries i a).mpr (Or.inr ⟨hin,ia⟩),fun _ h => h⟩

theoremₛ Fp_at_d.pad_l {ω A n m q W} (hw : M.IsOmega ω) (hm : M.mem m ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (fq sub) :
    ∃ r, Fp_at_d I ω A m r ∧ M.IsRestrictionOf I q r n ∧ Fp_le_d I r q := by
  obtain_dep ⟨P,U,product⟩ := fp_product_l hZF hw fa
  obtain_dep ⟨C,S,stage⟩ := product.prefix_l hZF hm
  obtain_dep ⟨p,hp,_⟩ := stage.top_l hZF hw hm fa
  balance via [((stage.conditions p).mp hp).splice_l hZF fq sub]

end YesMetaZFC.Model.Forcing.Internal

/-! ## 全乘积和有限前缀的同一泛型投影

投影滤子由原泛型条件在短前缀上的加强关系定义。任意前缀替换给出稠密要求的提升，
因此投影命中原模型全部稠密集；全乘积和长有限前缀分别提供真实实例。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Fp_project_d (C : M.Domain) (G : M.Domain → Prop) (q : M.Domain) : Prop :=
  M.mem q C ∧ ∃ p, G p ∧ Fp_le_d I p q

variable (hZF : M.Models ZF)
local_alias "J" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

private theoremₛ fp_project_generic_l {ω A n C S D V} {G}
    (small : Fp_prefix_d hZF ω A n C S)
    (typed : ∀ p, M.mem p D → ∃ m, Fp_at_d J ω A m p)
    (saturated : ∀ m p q, Fp_at_d J ω A m p → Fp_at_d J ω A m q → M.mem q D → M.mem p D)
    (order : ∀ p q, Entry_d M p q V ↔ M.mem p D ∧ M.mem q D ∧ Fp_le_d J p q)
    (long : ∀ p, M.mem p D → ∃ r q, M.mem r D ∧ Fp_le_d J r p ∧ M.mem q C ∧ Fp_le_d J r q)
    (generic : Generic_d M D V D G) : Generic_d M C S C (Fp_project_d J C G) := by
  have liftD (B : M.Domain) : ∃ E, ∀ p, M.mem p E ↔ M.mem p D ∧ ∃ q, M.mem q B ∧ M.mem q C ∧ Fp_le_d J p q :=
    letₛ E := ⟪p ∈ D | ∃ y ∈ B, y ∈ C ∧ Fp_le_d(p, y)⟫ using J in ⟨E,hE⟩
  refine ⟨fun q hq => ⟨hq.1,fp_ne_mem_l hZF hq.1⟩,?_,?_,?_,?_⟩
  · obtain_dep ⟨p,hp⟩ := generic.inhabited
    obtain_dep ⟨E,members⟩ := liftD C
    obtain_dep ⟨r,hr,hE⟩ := generic.meets p hp E (fun s hs => by
      obtain_dep ⟨r,q,hr,rs,hq,rq⟩ := long s hs.1
      exact ⟨r,⟨hr,fp_ne_mem_l hZF hr,(order r s).mpr ⟨hr,hs.1,rs⟩⟩,(members r).mpr ⟨hr,q,hq,hq,rq⟩⟩)
    balance via [members]
  · rintro p q ⟨_,r,hr,rp⟩ hq pq
    exact ⟨hq,r,hr,rp.trans_l J ((small.order p q).mp pq).2.2⟩
  · rintro p q ⟨hp,a,ha,ap⟩ ⟨hq,b,hb,bq⟩
    obtain_dep ⟨r,hr,ra,rb⟩ := generic.directed a b ha hb
    obtain_dep ⟨m,fr⟩ := typed r (generic.proper r hr).1
    have rp := ((order r a).mp ra).2.2.trans_l J ap
    have rq := ((order r b).mp rb).2.2.trans_l J bq
    have fp := (small.conditions p).mp hp
    obtain_dep ⟨s,cut,fs⟩ := fr.restrict_l hZF (rp.domain_l J fr fp)
    have hs := (small.conditions s).mpr fs
    exact ⟨s,⟨hs,r,hr,fp_le_of_restriction_l J cut⟩,
      (small.order s p).mpr ⟨hs,hp,fillₛ fp_restrict_le_l .. fp.domain cut rp⟩,
      (small.order s q).mpr ⟨hs,hq,fillₛ fp_restrict_le_l .. ((small.conditions q).mp hq).domain cut rq⟩⟩
  · rintro q ⟨hq,p,hp,pq⟩ B dense
    obtain_dep ⟨E,members⟩ := liftD B
    obtain_dep ⟨r,hr,rE⟩ := generic.meets p hp E (fun s hs => by
      obtain_dep ⟨m,fs⟩ := typed s hs.1
      have sq := ((order s p).mp hs.2.2).2.2.trans_l J pq
      have fq := (small.conditions q).mp hq
      have sub := sq.domain_l J fs fq
      obtain_dep ⟨a,cut,fa⟩ := fs.restrict_l hZF sub
      have ha := (small.conditions a).mpr fa
      obtain_dep ⟨b,ba,bB⟩ := dense a ⟨ha,fp_ne_mem_l hZF ha,
        (small.order a q).mpr ⟨ha,hq,fillₛ fp_restrict_le_l .. fq.domain cut sq⟩⟩
      obtain_dep ⟨r,fr,_,rb,entries⟩ := fs.splice_l hZF ((small.conditions b).mp ba.1) sub
      have rs := fp_splice_lower_l hZF cut ((small.order b a).mp ba.2.2).2.2 entries
      have rD := saturated m r s fr fs hs.1
      exact ⟨r,⟨rD,fp_ne_mem_l hZF rD,(order r s).mpr ⟨rD,hs.1,rs⟩⟩,(members r).mpr ⟨rD,b,bB,ba.1,rb⟩⟩)
    obtain_dep ⟨_,b,bB,bC,rb⟩ := (members r).mp rE
    exact ⟨b,⟨bC,r,hr,rb⟩,bB⟩

private theoremₛ fp_project_cut_l {ω A n m C S D p} (small : Fp_prefix_d hZF ω A n C S)
    (hp : M.mem p D) (fp : Fp_at_d J ω A m p) (sub : M.MemberSubset n m) :
    ∃ r q, M.mem r D ∧ Fp_le_d J r p ∧ M.mem q C ∧ Fp_le_d J r q := by
  obtain_dep ⟨q,cut,fq⟩ := fp.restrict_l hZF sub
  exact_pack ⟨p,q,hp,Fp_le_d.refl_l J p,(small.conditions q).mpr fq,fp_le_of_restriction_l J cut⟩

theoremₛ Fp_prefix_d.project_generic_l {ω A n m C S D V} {G}
    (small) (large : Fp_prefix_d hZF ω A m D V)
    (sub : M.MemberSubset n m) (generic) : Generic_d M C S C (Fp_project_d J C G) := by
  apply fp_project_generic_l hZF small (fun p hp => ⟨m,(large.conditions p).mp hp⟩) ?_ large.order ?_ generic
  · exact fun k p q fp fq hq =>
      (large.conditions p).mpr (fq.domain.eq hZF.1 ((large.conditions q).mp hq).domain ▸ fp)
  · exact fun p hp => fp_project_cut_l hZF small hp ((large.conditions p).mp hp) sub

theoremₛ Fp_product_d.project_generic_l {ω A n C S P V W} {G}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (fa : M.IsSetFunctionFromTo J A ω W)
    (product : Fp_product_d hZF ω A P V) (small)
    (generic : Generic_d M P V P G) : Generic_d M C S C (Fp_project_d J C G) := by
  apply fp_project_generic_l hZF small (fun p hp => ((product.conditions p).mp hp).elim fun m h => ⟨m,h.2⟩) ?_ product.order ?_ generic
  · intro m p q fp fq hq
    obtain_dep ⟨k,hk,fq'⟩ := (product.conditions q).mp hq
    exact (product.conditions p).mpr ⟨m,(fq.domain.eq hZF.1 fq'.domain).symm ▸ hk,fp⟩
  · intro p hp
    obtain_dep ⟨m,hm,fp⟩ := (product.conditions p).mp hp
    rcases omega_linear_subset_l hZF hw hn hm with nm | mn
    · exact fp_project_cut_l hZF small hp fp nm
    · obtain_dep ⟨r,fr,_,rp⟩ := fp.pad_l hZF hw hn fa mn
      exact_pack ⟨r,r,(product.conditions r).mpr ⟨n,hn,fr⟩,rp,(small.conditions r).mpr fr,Fp_le_d.refl_l J r⟩

private theoremₛ fp_product_at_of_domain_l {ω A n P V p}
    (product : Fp_product_d hZF ω A P V) (hp : M.mem p P) (dom : M.IsDomainOf J n p) :
    Fp_at_d J ω A n p := by
  obtain_dep ⟨_,_,fp⟩ := (product.conditions p).mp hp
  exact fp.domain.eq hZF.1 dom ▸ fp

/-- 固定长度前缀由全乘积及其定义域唯一决定，不另依赖字母表呈示。 -/
theoremₛ Fp_prefix_d.product_read_l {ω A n C S P V}
    (stage : Fp_prefix_d hZF ω A n C S) (product hn) :
    (∀ p, M.mem p C ↔ M.mem p P ∧ M.IsDomainOf J n p) ∧
      ∀ p q, Entry_d M p q S ↔ M.mem p C ∧ M.mem q C ∧ Entry_d M p q V := by
  have read p : M.mem p C ↔ M.mem p P ∧ M.IsDomainOf J n p :=
    ⟨fun hp => let fp := (stage.conditions p).mp hp; ⟨(product.conditions p).mpr ⟨n,hn,fp⟩,fp.domain⟩,
      fun ⟨hp,dom⟩ => (stage.conditions p).mpr (fp_product_at_of_domain_l hZF product hp dom)⟩
  exact ⟨read,fun p q => (stage.order p q).trans (and_congr_right fun hp => and_congr_right fun hq =>
    ⟨fun le => (product.order p q).mpr ⟨((read p).mp hp).1,((read q).mp hq).1,le⟩,
      fun pq => ((product.order p q).mp pq).2.2⟩)⟩

/-- 两个字母表呈示同一全乘积时，固定长度的前缀也相同。 -/
theoremₛ Fp_prefix_d.rebase_l {ω A A' n C S P V}
    (stage product)
    (other : Fp_product_d hZF ω A' P V) (hn) : Fp_prefix_d hZF ω A' n C S :=
  ⟨fun p => ((stage.product_read_l hZF product hn).1 p).trans
    ⟨fun ⟨hp,dom⟩ => fp_product_at_of_domain_l hZF other hp dom,
      fun fp => ⟨(other.conditions p).mpr ⟨n,hn,fp⟩,fp.domain⟩⟩,stage.order⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 逐位置一致的乘积条件有实际共同加强

每行是内部有限初段函数，公共位置一致即意味着两行按包含可比。
在较长外层定义域上逐行取较大者；替代给出同一模型中的共同加强。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

noncomputable def Fp_agree_d (n p q : M.Domain) : Prop := ∀ i, M.mem i n → ∀ a b,
  Entry_d M i a p → Entry_d M i b q → Agree_d I a b

private theoremₛ fs_comparable_l {ω X Y n m p q} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.mem m ω) (fp : M.IsSetFunctionFromTo I p n X)
    (fq : M.IsSetFunctionFromTo I q m Y) (agree : Agree_d I p q) :
    M.MemberSubset p q ∨ M.MemberSubset q p := by
  have sub {X Y n m p q} (fp : M.IsSetFunctionFromTo I p n X) (fq : M.IsSetFunctionFromTo I q m Y)
      (agree : Agree_d I p q) (nm : M.MemberSubset n m) : M.MemberSubset p q := by
    intro v hv
    obtain_dep ⟨i,x,pair⟩ := fp.1.1 v hv
    obtain_dep ⟨y,_,iy⟩ := fq.2.2 i (nm i (fp.input_mem_of_pairMember ⟨v,pair,hv⟩))
    obtain_dep ⟨w,pair',hw⟩ := (agree i x y ⟨v,pair,hv⟩ iy).symm ▸ iy
    exact (I).unique pair' pair ▸ hw
  rcases omega_linear_subset_l hZF hw hn hm with nm | mn
  · exact Or.inl (sub fp fq agree nm)
  · exact Or.inr (sub fq fp (fun i y x iy ix => (agree i x y ix iy).symm) mn)

private theoremₛ fp_join_l {ω A n m p q} (hw)
    (fp : Fp_at_d I ω A n p) (fq : Fp_at_d I ω A m q) (nm : M.MemberSubset n m)
    (agree : ∀ i a b, Entry_d M i a p → Entry_d M i b q → Agree_d I a b) :
    ∃ r, Fp_at_d I ω A m r ∧ Fp_le_d I r p ∧ Fp_le_d I r q := by
  have total i (hi : M.mem i m) :
      ∃ a, (Entry_d M i a p ∨ Entry_d M i a q) ∧
        ∀ b, (Entry_d M i b p ∨ Entry_d M i b q) → ∀ z, M.mem z b → M.mem z a := by
    obtain_dep ⟨b,ib⟩ := (fq.domain i).mp hi
    rcases Classical.em (∃ a, Entry_d M i a p) with ⟨a,ia⟩ | no
    · obtain_dep ⟨X,k,iX,hk,fa⟩ := fp.coordinates i a ia
      obtain_dep ⟨Y,l,iY,hl,fb⟩ := fq.coordinates i b ib
      rcases fs_comparable_l hZF hw hk hl fa fb (agree i a b ia ib) with ab | ba
      · exact ⟨b,Or.inr ib,fun c hc => hc.elim
          (fun ic => fp.function.2 i c a ic ia ▸ ab) (fun ic => fq.function.2 i c b ic ib ▸ fun _ h => h)⟩
      · exact ⟨a,Or.inl ia,fun c hc => hc.elim
          (fun ic => fp.function.2 i c a ic ia ▸ fun _ h => h) (fun ic => fq.function.2 i c b ic ib ▸ ba)⟩
    · exact ⟨b,Or.inr ib,fun c hc => hc.elim
        (fun ic => (no ⟨c,ic⟩).elim) (fun ic => fq.function.2 i c b ic ib ▸ fun _ h => h)⟩
  have unique i (_ : M.mem i m) a b
      (ha : (Entry_d M i a p ∨ Entry_d M i a q) ∧
        ∀ c, (Entry_d M i c p ∨ Entry_d M i c q) → ∀ z, M.mem z c → M.mem z a)
      (hb : (Entry_d M i b p ∨ Entry_d M i b q) ∧
        ∀ c, (Entry_d M i c p ∨ Entry_d M i c q) → ∀ z, M.mem z c → M.mem z b) :
      a = b :=
    hZF.1.eq_of_same_members a b (fun v => ⟨hb.2 a ha.1 v,ha.2 b hb.1 v⟩)
  letₛ (via [total,unique]) W := ⟪i ∈ m ↦ a |
    (Entry_d(i, a, p) ∨ Entry_d(i, a, q)) ∧ ∀ b, (Entry_d(i, b, p) ∨ Entry_d(i, b, q)) → b ⊆ a⟫ using I
  letₛ r := ⟪i ∈ m ↦ a ∈ W |
    (Entry_d(i, a, p) ∨ Entry_d(i, a, q)) ∧ ∀ b, (Entry_d(i, b, p) ∨ Entry_d(i, b, q)) → b ⊆ a⟫
    using I with fn, entries
  case bound => exact fun i a hi ha => (hW a).mpr ⟨i,hi,ha⟩
  have below {s} (bounds : ∀ i a, Entry_d M i a s → M.mem i m)
      (old : ∀ i a, Entry_d M i a s → Entry_d M i a p ∨ Entry_d M i a q) : Fp_le_d I r s := by
    intro i a ia
    obtain_dep ⟨b,_,ib⟩ := fn.2.2 i (bounds i a ia)
    exact ⟨b,ib,(((entries i b).mp ib).2).2 a (old i a ia)⟩
  exact ⟨r,⟨fn.1,fn.2.1,fun i a ia => ((((entries i a).mp ia).2).1).elim
    (fp.coordinates i a) (fq.coordinates i a)⟩,
    below (fun i a ia => nm i ((fp.domain i).mpr ⟨a,ia⟩)) (fun _ _ => Or.inl),
    below (fun i a ia => (fq.domain i).mpr ⟨a,ia⟩) (fun _ _ => Or.inr)⟩

theoremₛ Fp_product_d.compatible_l {ω A P R p q} (hw)
    (product : Fp_product_d hZF ω A P R) (hp : M.mem p P) (hq : M.mem q P)
    (agree : ∀ i a b, Entry_d M i a p → Entry_d M i b q → Agree_d I a b) : Cmp_d M P R P p q := by
  obtain_dep ⟨n,hn,fp⟩ := (product.conditions p).mp hp
  obtain_dep ⟨m,hm,fq⟩ := (product.conditions q).mp hq
  have result {n m p q} (fp : Fp_at_d I ω A n p) (fq : Fp_at_d I ω A m q) (hm : M.mem m ω)
      (nm : M.MemberSubset n m) (agree : ∀ i a b, Entry_d M i a p → Entry_d M i b q → Agree_d I a b) :
      ∃ r, M.mem r P ∧ Fp_le_d I r p ∧ Fp_le_d I r q := by
    obtain_dep ⟨r,fr,rp,rq⟩ := fp_join_l hZF hw fp fq nm agree
    exact ⟨r,(product.conditions r).mpr ⟨m,hm,fr⟩,rp,rq⟩
  obtain_dep ⟨r,hr,rp,rq⟩ : ∃ r, M.mem r P ∧ Fp_le_d I r p ∧ Fp_le_d I r q := by
    rcases omega_linear_subset_l hZF hw hn hm with nm | mn
    · exact result fp fq hm nm agree
    · obtain_dep ⟨r,hr,rq,rp⟩ := result fq fp hn mn
        (fun i b a ib ia k y x ky kx => (agree i a b ia ib k x y kx ky).symm)
      exact ⟨r,hr,rp,rq⟩
  exact ⟨r,⟨hr,fp_ne_mem_l hZF hr,(product.order r p).mpr ⟨hr,hp,rp⟩⟩,
    (product.order r q).mpr ⟨hr,hq,rq⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 前缀与固定空前缀尾条件的实际拼接

拼接关系记录完整图方程。有限前缀域以及尾条件的共同前缀，使整块的加强
恰好分解为前缀加强和尾条件加强；内部有限长度仍可变。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ft_join_d / ft_join_m (n q t p) in M :=
  ⟪(∀ v ∈ p, ∃ i s, kpair_sat_l(v, i, s)) ∧ (∀ i s, entry_sat_l(i, s, p) ↔ entry_sat_l(i, s, q) ∨ (i ∉ n ∧
    entry_sat_l(i, s, t)))⟫


theoremₛ Ft_join_d.unique_l (hE : Extensional M) {n q t p p' : M.Domain}
    (h : Ft_join_d n q t p) (k : Ft_join_d n q t p') : p = p' :=
  entry_ext_l M hE h.1 k.1 (fun i s => (h.2 i s).trans (k.2 i s).symm)

variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Ft_join_d.prefix_l .. (h)
    (rel : M.IsSetRelation I q) (domain : M.IsDomainOf I n q) : M.IsRestrictionOf I q p n :=
  fp_join_prefix_l hZF rel domain h.2

/-- 任意尾块和原前缀实际产生同一全乘积中的拼接块。 -/
theoremₛ Fp_at_d.join_l {ω A n m b q t} (tail : Fp_at_d I ω A m t)
    (front : Fp_at_d I ω A n q) (base : M.IsDomainOf I n b) (cut : M.IsRestrictionOf I b t n) :
    ∃ p, Fp_at_d I ω A m p ∧ Ft_join_d n q t p := by
  have sub : M.MemberSubset n m := fun i hi => by
    obtain_dep ⟨s,is⟩ := (base i).mp hi
    exact (tail.domain i).mpr ⟨s,((cut.2 i s).mp is).2⟩
  obtain_dep ⟨p,fp,_,_,entries⟩ := tail.splice_l hZF front sub
  exact ⟨p,fp,fp.function.1,entries⟩

/-- 全条件的长度覆盖前缀时，取原限制并把尾部的前缀重置为指定基块。 -/
theoremₛ Fp_at_d.tail_split_l {ω A n m b p} (fp : Fp_at_d I ω A m p)
    (base : Fp_at_d I ω A n b) (sub : M.MemberSubset n m) :
    ∃ q t, Fp_at_d I ω A n q ∧ M.IsRestrictionOf I q p n ∧ Fp_at_d I ω A m t ∧
      M.IsRestrictionOf I b t n ∧ Ft_join_d n q t p := by
  obtain_dep ⟨q,cut,fq⟩ := fp.restrict_l hZF sub
  obtain_dep ⟨t,ft,reset,_,entries⟩ := fp.splice_l hZF base sub
  refine_pack ⟨q,t,fq,cut,ft,reset,fp.function.1,fun i s => ⟨?_,?_⟩⟩
  · intro is
    rcases Classical.em (M.mem i n) with hi | hi
    · exact Or.inl ((cut.2 i s).mpr ⟨hi,is⟩)
    · exact Or.inr ⟨hi,(entries i s).mpr (Or.inr ⟨hi,is⟩)⟩
  · rintro (is | ⟨hi,is⟩)
    · exact ((cut.2 i s).mp is).2
    · exact ((entries i s).mp is).elim (fun ib => (hi ((base.domain i).mpr ⟨s,ib⟩)).elim) And.right

theoremₛ Ft_join_d.order_l {n b q q' t t' p p'}
    (h) (h' : Ft_join_d n q' t' p')
    (domain) (domain' : M.IsDomainOf I n q')
    (cut) (cut' : M.IsRestrictionOf I b t' n) :
    Fp_le_d I p p' ↔ Fp_le_d I q q' ∧ Fp_le_d I t t' := by
  constructor
  · intro le
    constructor
    · intro i s is
      obtain_dep ⟨r,ir,sr⟩ := le i s ((h'.2 i s).mpr (Or.inl is))
      exact ⟨r,((h.2 i r).mp ir).elim id (fun hn => (hn.1 ((domain' i).mpr ⟨s,is⟩)).elim),sr⟩
    · intro i s is
      rcases Classical.em (M.mem i n) with hi | hi
      · exact ⟨s,((cut.2 i s).mp ((cut'.2 i s).mpr ⟨hi,is⟩)).2,fun _ h => h⟩
      · obtain_dep ⟨r,ir,sr⟩ := le i s ((h'.2 i s).mpr (Or.inr ⟨hi,is⟩))
        exact ⟨r,((h.2 i r).mp ir).elim (fun iq => (hi ((domain i).mpr ⟨r,iq⟩)).elim) And.right,sr⟩
  · rintro ⟨old,tail⟩ i s is
    rcases (h'.2 i s).mp is with is | ⟨hi,is⟩
    · obtain_dep ⟨r,ir,sr⟩ := old i s is; exact ⟨r,(h.2 i r).mpr (Or.inl ir),sr⟩
    · obtain_dep ⟨r,ir,sr⟩ := tail i s is; exact ⟨r,(h.2 i r).mpr (Or.inr ⟨hi,ir⟩),sr⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 全乘积稠密任务与冻结前缀相容

把原全乘积稠密集投影到当前有限前缀；该投影是原模型中的实际稠密集合。
当前前缀泛型命中它，给出同一稠密集中的有限条件及已经接受的精确前缀。
先追加一个空坐标再使用稠密性，因此余下任务非空且有实际内部自然数终点。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_product_d.task_l {ω A P R n C S D κ} (h : Fp_product_d hZF ω A P R)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (alphabet : Entry_d M n κ A) (stage : Fp_prefix_d hZF ω A n C S)
    {H} (generic : Generic_d M C S C H)
    (dense : Dense_set_d M P R P D) :
    ∃ m d q, M.mem m ω ∧ M.mem n m ∧ M.mem d D ∧ Fp_at_d I ω A m d ∧
      M.IsRestrictionOf I q d n ∧ H q := by
  letₛ E := ⟪q ∈ C |
    ∃ d ∈ D, Formula.satisfies_isRestriction_iff(q, d, n) ∧ ∃ s, entry_sat_l(n, s, d)⟫ using I
  have meet q (hq : M.mem q C) : ∃ s, M.mem s C ∧ Entry_d M s q S ∧ M.mem s E := by
    have fq := (stage.conditions q).mp hq
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    obtain_dep ⟨n',succ,hn'⟩ := hw.1.2 n hn
    obtain_dep ⟨t,ft,ending⟩ := fq.snoc_l hZF hw hn succ alphabet ⟨o,ho,fp_empty_seq_l I empty⟩
    have tp := (h.conditions t).mpr ⟨n',hn',ft⟩
    obtain_dep ⟨d,dt,dD⟩ := dense.2 t tp (fp_ne_mem_l hZF tp)
    obtain_dep ⟨m,hm,fd⟩ := (h.conditions d).mp dt.1
    have le₀ := ((h.order d t).mp dt.2.2).2.2
    have nm := le₀.domain_l I fd ft n succ.predecessor_mem
    have le := le₀.trans_l I fun i a ia =>
      ⟨a,(ending.entries_l I hZF.1 fq.domain i a).mpr (Or.inl ia),fun _ h => h⟩
    obtain_dep ⟨s,cut,fs⟩ := fd.restrict_l hZF (le.domain_l I fd fq)
    have hs := (stage.conditions s).mpr fs
    exact ⟨s,hs,(stage.order s q).mpr ⟨hs,hq,fillₛ fp_restrict_le_l .. fq.domain cut le⟩,
      (hE s).mpr ⟨hs,d,dD,cut,(fd.domain n).mp nm⟩⟩
  obtain_dep ⟨p,hp⟩ := generic.inhabited
  obtain_dep ⟨q,hq,qE⟩ := generic.meets p hp E (fun s hs => by
    obtain_dep ⟨t,ht,ts,tE⟩ := meet s hs.1
    exact ⟨t,⟨ht,fp_ne_mem_l hZF ht,ts⟩,tE⟩)
  obtain_dep ⟨_,d,dD,cut,row⟩ := (hE q).mp qE
  obtain_dep ⟨m,hm,fd⟩ := (h.conditions d).mp (dense.1 d dD).1
  exact_pack ⟨m,d,q,hm,(fd.domain n).mpr row,dD,fd,cut,hq⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原乘积泛型由各坐标滤子精确恢复

逐坐标接受原条件，即与每个原泛型条件逐行相容。实际共同加强和
地模型中的判定稠密集遂恢复原泛型成员关系；不对外部谓词作内部有限归纳。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_product_d.generic_rows_l {ω A P R q} {G}
    (product : Fp_product_d hZF ω A P R) (hw : M.IsOmega ω)
    (generic : Generic_d M P R P G) (hq : M.mem q P) :
    G q ↔ ∀ i a, Entry_d M i a q →
      ∃ p b, G p ∧ Entry_d M i b p ∧ M.MemberSubset a b := by
  constructor
  · exact fun gq i a ia => ⟨q,a,gq,ia,fun _ h => h⟩
  · intro rows
    apply (generic.mem_iff_compatible_l hZF (product.order_l hZF) hq).mpr
    intro p gp
    apply product.compatible_l hZF hw (generic.proper p gp).1 hq
    intro i a b ia ib
    obtain_dep ⟨s,c,gs,ic,bc⟩ := rows i b ib
    obtain_dep ⟨r,gr,rp,rs⟩ := generic.directed p s gp gs
    obtain_dep ⟨m,_,fr⟩ := (product.conditions r).mp (generic.proper r gr).1
    obtain_dep ⟨t,it,sa⟩ := ((product.order r p).mp rp).2.2 i a ia
    obtain_dep ⟨u,iu,cu⟩ := ((product.order r s).mp rs).2.2 i c ic
    have bt : M.MemberSubset b t := fun z hz => fr.function.2 i u t iu it ▸ cu z (bc z hz)
    obtain_dep ⟨_,_,_,_,ft⟩ := fr.coordinates i t it
    rintro k x y ⟨v,pair,hv⟩ ⟨w,pair',hw⟩
    exact ft.1.2 k x y ⟨v,pair,sa v hv⟩ ⟨w,pair',bt w hw⟩

/-- 在原 G 内选择严格超过指定前缀的稠密任务，供原泛型的有限历史使用。 -/
theoremₛ Fp_product_d.task_in_generic_l {ω A P R n W D} {G}
    (product hw) (hn : M.mem n ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (generic) (dense : Dense_set_d M P R P D) :
    ∃ m d, M.mem m ω ∧ M.mem n m ∧ G d ∧ M.mem d D ∧ Fp_at_d I ω A m d := by
  obtain_dep ⟨s,succ,hs⟩ := hw.1.2 n hn
  obtain_dep ⟨C,S,stage⟩ := product.prefix_l hZF hs
  obtain_dep ⟨a,ha,p,gp,pa⟩ := (product.project_generic_l hZF hw hs fa stage generic).inhabited
  have aP := ((stage.product_read_l hZF product hs).1 a).mp ha |>.1
  have ga := generic.upward p a gp aP ((product.order p a).mpr ⟨(generic.proper p gp).1,aP,pa⟩)
  obtain_dep ⟨d,gd,dD,da⟩ := generic.meets_below_l hZF (product.order_l hZF) ga
    (fun q hq => dense.2 q hq.1 hq.2.1)
  obtain_dep ⟨m,hm,fd⟩ := (product.conditions d).mp (generic.proper d gd).1
  have bound := ((product.order d a).mp da).2.2.domain_l I fd ((stage.conditions a).mp ha)
  exact_pack ⟨m,d,hm,bound n succ.predecessor_mem,gd,dD,fd⟩

end YesMetaZFC.Model.Forcing.Internal
