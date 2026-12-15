import YesMetaZFC.Model.Forcing.Truth.Definability
import YesMetaZFC.Model.Forcing.Names.PairConstruction
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Model.Forcing.Extension.Isomorphism
import YesMetaZFC.Model.Forcing.Maximum.Bounded
import YesMetaZFC.Model.SmallGraph.ZFC
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 实际地模型泛型滤子实例

二元布尔条件在原小图 ZFC 模型中编码，顶原子的主滤子遇到该模型的每个稠密集。
该实例验证内部泛型接口；不把它称为无原子 Cohen 力迫的泛型滤子。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SmallGraph
attribute [local implicit_reducible] sg_model SetTheory.Definitional.Project.FirstOrderSemantics.reduct

noncomputable def two_code_l : Bool → WF_graph.{0}
  | false => WF_graph.empty
  | true => WF_graph.root_sum (fun _ : PUnit => WF_graph.empty)

theoremₛ two_ne_l : SG_set.mk (two_code_l true) ≠ SG_set.mk (two_code_l false) := fun h =>
  SG_set.not_mem_empty _ (h ▸ (SG_set.mem_sum _ _).mpr ⟨PUnit.unit, rfl⟩)

theoremₛ two_code_injective_l : Function.Injective (fun b => SG_set.mk (two_code_l b)) := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact (two_ne_l h).elim | exact (two_ne_l h.symm).elim

noncomputable def two_order_l : PO_pre Bool where
  le a b := a = false ∨ b = true
  le_refl a := by cases a <;> simp
  le_trans := by intro a b c h k; cases a <;> cases b <;> cases c <;> simp_all

noncomputable def two_conditions_l : SG_set.{0} := condition_set_l two_code_l
noncomputable def two_relation_l : SG_set.{0} := order_set_l two_order_l.le two_code_l
noncomputable def two_zero_l : SG_set.{0} := SG_set.mk (two_code_l false)
noncomputable def two_one_l : SG_set.{0} := SG_set.mk (two_code_l true)

theoremₛ two_cond_order_l : Cond_order_d sg_structure two_conditions_l two_relation_l two_zero_l := by
  have mem {p} (hp : p ∈ two_conditions_l) := (SG_set.mem_sum two_code_l p).mp hp
  have ord := order_mem_l two_order_l.le two_code_l two_code_injective_l
  refine ⟨fun p hp => ?_, fun p q r hp hq hr h k => ?_, fun p hp hz => ?_⟩
  · obtain ⟨a, rfl⟩ := mem hp; exact (ord a a).mpr (two_order_l.le_refl a)
  · obtain ⟨a, rfl⟩ := mem hp; obtain ⟨b, rfl⟩ := mem hq; obtain ⟨c, rfl⟩ := mem hr
    exact (ord a c).mpr (two_order_l.le_trans ((ord a b).mp h) ((ord b c).mp k))
  · obtain ⟨a, rfl⟩ := mem hp
    exact congrArg (fun a => SG_set.mk (two_code_l a)) (((ord a false).mp hz).elim id Bool.noConfusion)

noncomputable def two_filter_l (p : SG_set.{0}) : Prop :=
  p ∈ two_conditions_l ∧ Entry_d sg_structure two_one_l p two_relation_l

theoremₛ two_generic_l : Generic_d sg_structure two_conditions_l two_relation_l two_zero_l two_filter_l := by
  apply generic_atom_l two_cond_order_l
    (a := two_one_l) ((SG_set.mem_sum two_code_l _).mpr ⟨true, rfl⟩) two_ne_l
  intro p hp
  obtain ⟨_ | _, rfl⟩ := (SG_set.mem_sum two_code_l p).mp hp.1
  · exact False.elim (hp.2.1 rfl)
  · exact two_cond_order_l.refl _ ((SG_set.mem_sum two_code_l _).mpr ⟨true, rfl⟩)

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部名称扩张的全收集模式

在“源子名称 × 条件集”上，内部收集为每个能够力迫见证的条件选取一个名称。
无见证的输入用空名称处理；随后分离有效名称并统一加上一个被接受的标签。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)

local_alias "E" => extension_l M hZF B R z U
include O hZF hU

section
variable {n : Nat} (φ : BinarySchema n)

private set_predicate Coll_wit_d / coll_wit_m (e:assign[n] B R z k v) in M :=
  ⟪∃ a p, kpair_sat_l(k, a, p) ∧
    witness_sat_l[{ code := φ.code }] (consₛ(a, e), B, R, z, p, v)⟫

end

omit O hZF hU in
private theoremₛ env_sp_cons_push_l {n : Nat} (ρ : Env M n) (a : M.Domain)
    {f} (hf : f = ρ.free := by rfl) :
    (⟨fun i => Surface.sp_cons a (fun j => ρ.bound j) i, f⟩ : Env M (n + 1)) = ρ.push a := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)), hf⟩

private theoremₛ force_below_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    {ρ : Env M n} {η : Env (E) n} (hρ : Env_val_d hZF ρ η) {c} (hc : U c) (hsat : Formula.satisfies η φ) :
    ∃ r, U r ∧ Entry_d M r c R ∧ Forces_d M B R z φ ρ r := by
  have he := formula_eval_l O hZF hU φ hφ ρ η hρ
  obtain_dep ⟨p, hp, hpφ⟩ := he.2.mpr hsat
  obtain_dep ⟨r, hr, hrc, hrp⟩ := hU.directed c p hc hp
  have hr' := hU.proper r hr
  exact ⟨r, hr, hrc, he.1.1 p r (hU.proper p hp).1 ⟨hr'.1, hr'.2, hrp⟩ hpφ⟩

omit O hU in
private theoremₛ weighted_kpair_name_l {B S q : M.Domain} (R z : M.Domain) (U : M.Domain → Prop)
    (P : M.Domain → M.Domain → Prop)
    (hS : ∀ s, M.mem s S → Name_d M B s)
    (hq : ∀ v, M.mem v q ↔
      (∃ s, M.mem s S ∧ ∃ p, M.mem p B ∧ KPair_d M v s p) ∧
      ∃ s p, KPair_d M v s p ∧ P s p) :
    Name_d M B q ∧
      (∀ v, M.mem v q → ∃ s p, M.mem s S ∧ M.mem p B ∧ KPair_d M v s p) ∧
      (∀ s p, Entry_d M s p q ↔ M.mem s S ∧ M.mem p B ∧ P s p) ∧
      ∃ C : Name_quot_l M B R z U, Qval_d M B R z U q C := by
  have hmem v (hv : M.mem v q) : ∃ s p, M.mem s S ∧ M.mem p B ∧ KPair_d M v s p := by
    obtain_dep ⟨⟨s, hs, p, hp, hv⟩, _⟩ := (hq v).mp hv
    exact ⟨s, p, hs, hp, hv⟩
  have hN : Name_d M B q := (name_unfold_l M (name_ops_l M hZF) B q).mpr fun v hv => by
    obtain_dep ⟨s, p, hs, hp, hv⟩ := hmem v hv
    exact ⟨s, p, hv, hp, hS s hs⟩
  refine ⟨hN, hmem, fun s p => ⟨?_, ?_⟩, name_value_l hN⟩
  · rintro ⟨v, hv, hvq⟩
    obtain_dep ⟨⟨s', hs', p', hp', hv''⟩, _, _, hv', hP⟩ := (hq v).mp hvq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv''
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    exact ⟨hs', hp', hP⟩
  · rintro ⟨hs, hp, hP⟩
    obtain_dep ⟨v, hv⟩ := (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total s p
    exact ⟨v, hv, (hq v).mpr ⟨⟨s, hs, p, hp, hv⟩, s, p, hv, hP⟩⟩

theoremₛ internal_collection_l {n} (φ : BinarySchema n) (η : Env E n) (A : (E).Domain)
    (h : ∀ x : (E).Domain, x ∈ A → ∃ y : (E).Domain,
      φ.denote η x y) :
    ∃ C : (E).Domain, ∀ x : (E).Domain, x ∈ A → ∃ y : (E).Domain,
      y ∈ C ∧ φ.denote η x y := by
  simp only [BinarySchema.denote_iff] at h ⊢
  classical
  obtain_dep ⟨ρ, hρ⟩ := lift_env_l hZF η
  obtain_dep ⟨t, ht, hA⟩ := value_name_l A
  obtain_dep ⟨S, htS, hS⟩ := ht
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ K := ⟪S × B⟫ using I
  letₛ e := ⟪∅[M]⟫
  have hen := name_empty_l M (KP.exists_pair (ZF.modelsKP hZF)) B e he
  let δ := ((ρ.push B).push R).push z
  let ψ : BinarySchema (n + 3) := {
    code := closedₛ coll_wit_m φ (fun i => .bound ⟨i.val + 5, by omega⟩)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hψ k v : ψ.denote δ k v ↔ ∃ a p, KPair_d M k a p ∧ Name_d M B v ∧
      ∀ w, Name_d M B w → Forces_d M B R z φ.code.erase ((ρ.push a).push w) p →
        Forces_d M B R z φ.code.erase ((ρ.push a).push v) p := by
    let η a : Env M (n + 1) :=
      ⟨fun i => Surface.sp_cons a (fun j => ρ.bound j) i, ((δ.push k).push v).free⟩
    have read : ψ.denote δ k v ↔ ∃ a p, KPair_d M k a p ∧ Name_d M B v ∧
        ∀ w, Name_d M B w → Forces_d M B R z φ.code.erase ((η a).push w) p →
          Forces_d M B R z φ.code.erase ((η a).push v) p :=
      readₛ coll_wit_sat_l (hExt := hZF.1) φ ..
    have hs a : η a = ρ.push a := env_sp_cons_push_l ρ a
    simpa only [hs] using read
  obtain_dep ⟨T, hT⟩ := ZF.collection_exists_d hZF ψ δ K (fun k hk => by
    obtain_dep ⟨a, _, p, _, hk⟩ := (hK k).mp hk
    by_cases h : ∃ v, Name_d M B v ∧ Forces_d M B R z φ.code.erase ((ρ.push a).push v) p
    · obtain_dep ⟨v, hv, hφ⟩ := h
      exact ⟨v, (hψ k v).mpr ⟨a, p, hk, hv, fun _ _ _ => hφ⟩⟩
    · exact ⟨e, (hψ k e).mpr ⟨a, p, hk, hen, fun v hv hφ => False.elim (h ⟨v, hv, hφ⟩)⟩⟩)
  letₛ F := ⟪v ∈ T | Name_d(B, v)⟫
  obtain_dep ⟨b, hb⟩ := hU.inhabited
  letₛ q := ⟪v ∈ F ×ₖ B | ∃ w p, kpair0_sat_l(v, w, p) ∧ p = b⟫
  obtain_dep ⟨_, _, hqE, C, hC⟩ := weighted_kpair_name_l hZF R z U
    (fun _ p => p = b) (fun v hv => ((hF v).mp hv).2) hq
  refine ⟨C, fun x hx => ?_⟩
  obtain_dep ⟨a, c, ha, hc, hax⟩ := (qval_mem_l O hZF hU hA).mp hx
  obtain_dep ⟨y, hxy⟩ := h x hx
  obtain_dep ⟨v, hv, hvy⟩ := value_name_l y
  obtain_dep ⟨r, hr, _, hrφ⟩ := force_below_l O hZF hU φ.code.erase φ.code.closed
    (env_val_push_l hZF (env_val_push_l hZF hρ hax) hvy) hc hxy
  obtain_dep ⟨k, hk⟩ := I.total a r
  obtain_dep ⟨w, hwT, hw⟩ := hT k ((hK k).mpr ⟨a, (supp_entry_l M hS htS ha).1, r, (hU.proper r hr).1, hk⟩)
  obtain_dep ⟨a', r', hk', hwN, hwφ⟩ := (hψ k w).mp hw
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hk hk'
  obtain_dep ⟨y', hwy⟩ := name_value_l (R := R) (z := z) (U := U) hwN
  refine ⟨y', (qval_mem_l O hZF hU hC).mpr ⟨w, b, (hqE w b).mpr ⟨(hF w).mpr ⟨hwT, hwN⟩,
    (hU.proper b hb).1, rfl⟩, hb, hwy⟩, ?_⟩
  exact (forcing_truth_l O hZF hU φ.code.erase φ.code.closed _ _
    (env_val_push_l hZF (env_val_push_l hZF hρ hax) hwy)).mp ⟨r, hr, hwφ v hv hrφ⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 幂集保持：将扩张子集正规化为地模型有界名称

源名称的闭支撑 S 给出内部界 S×B。扩张中的每个子集都可用这个界的一个内部
子集名称表示；模型的幂集公理因此足以收集全部扩张子集，不取宿主的全幂集。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SmallGraph
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Sub_name_d / sub_name_m (R t s) in M :=
  ⟪∀ a b, entry_sat_l(a, b, s) → source_sat_l(R, t, a, b)⟫


theoremₛ sub_name_val_l {M : SetTheory.Structure.{u}} {B R z} {U : M.Domain → Prop}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
    {s t} {x y : Name_quot_l M B R z U} (hs : Qval_d M B R z U s x) (ht : Qval_d M B R z U t y)
    (h : Sub_name_d M R t s) : ∀ w, w ∈ x → w ∈ y := by
  intro w hw
  balance [source_val_l, h] via [(qval_mem_l O hZF hU hs).mp hw]

variable {M} {B R z : M.Domain} {U : M.Domain → Prop}
  (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)

include O hZF hU

/-- 子集名称只使用原支撑中的子名称；每个系数加强某个原成员系数。 -/
theoremₛ normalize_name_l {S s t} (hS : Supp_d M B S) (htS : M.mem t S)
    {x y} (hs ht)
    (hxy : ∀ w, w ∈ x → w ∈ y) :
    ∃ q, Name_d M B q ∧
      (∀ p, M.mem p q → ∃ a b, M.mem a S ∧ M.mem b B ∧ KPair_d M p a b) ∧
      Sub_name_d M R t q ∧ Qval_d M B R z U q x := by
  letₛ q := ⟪p ∈ S ×ₖ B | ∃ a b, kpair0_sat_l(p, a, b) ∧
    source_sat_l(R, t, a, b) ∧ mem_force_sat_l(B, R, z, b, a, s)⟫
  obtain_dep ⟨hq, hqmem, he, w, hw⟩ := weighted_kpair_name_l hZF R z U
    (fun a b => Source_d M R t a b ∧ Mem_force_d M B R z b a s) (fun a ha => ⟨S, ha, hS⟩) hq
  have hwx : w = x := (extension_ext_l O hZF hU).eq_of_same_members _ _ fun a => ⟨fun ha => by
    obtain_dep ⟨b, p, hb, hp, hbv⟩ := (qval_mem_l O hZF hU hw).mp ha
    exact (qval_mem_forcing_l O hZF hU hbv hs).mp ⟨p, hp, ((he b p).mp hb).2.2.2⟩, fun ha => by
    obtain_dep ⟨b, c, hb, hc, hbv⟩ := (qval_mem_l O hZF hU ht).mp (hxy a ha)
    obtain_dep ⟨p, hp, hmem⟩ := (qval_mem_forcing_l O hZF hU hbv hs).mpr ha
    obtain_dep ⟨d, hd, hdc, hdp⟩ := hU.directed c p hc hp
    have hd' := hU.proper d hd
    exact (qval_mem_l O hZF hU hw).mpr ⟨b, d, (he b d).mpr ⟨(supp_entry_l M hS htS hb).1, hd'.1,
      ⟨c, hb, hdc⟩, (regular_mem_l O b s).1 p d (hU.proper p hp).1 ⟨hd'.1, hd'.2, hdp⟩ hmem⟩, hd, hbv⟩⟩
  exact_pack ⟨q, hq, hqmem, fun a b h => ((he a b).mp h).2.2.1, hwx ▸ hw⟩

local_alias "E" => extension_l M hZF B R z U

theoremₛ internal_power_l (A : (E).Domain) : ∃ P : (E).Domain, ∀ X : (E).Domain,
    X ∈ P ↔ ∀ Y : (E).Domain, Y ∈ X → Y ∈ A := by
  obtain_dep ⟨t, ht, hA⟩ := value_name_l A
  obtain_dep ⟨S, htS, hS⟩ := ht
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  letₛ K := ⟪𝒫((S × B as T))⟫ using I
  have hk s (hs : M.mem s K) : Name_d M B s := by
    refine_balance [name_adjoin_l, KP.exists_pair, ZF.modelsKP, KP.exists_union]
    intro p hp
    balance via [(hT p).mp ((hK s).mp hs p hp)]
  obtain_dep ⟨b, hb⟩ := hU.inhabited
  letₛ q := ⟪p ∈ K ×ₖ B | ∃ s r, kpair0_sat_l(p, s, r) ∧ r = b ∧ sub_name_sat_l(R, t, s)⟫
  obtain_dep ⟨_, _, he, P, hP⟩ := weighted_kpair_name_l hZF R z U
    (fun s r => r = b ∧ Sub_name_d M R t s) hk hq
  refine ⟨P, fun X => ⟨fun hX Y hY => ?_, fun hX => ?_⟩⟩
  · obtain_dep ⟨s, p, hs, _, hsv⟩ := (qval_mem_l O hZF hU hP).mp hX
    balance [sub_name_val_l, ((he s p).mp hs).2.2.2]
  · obtain_dep ⟨s, _, hsv⟩ := value_name_l X
    obtain_dep ⟨s', _, hs', hst, hv⟩ := normalize_name_l O hZF hU hS htS hsv hA hX
    have hsK : M.mem s' K := (hK s').mpr fun p hp => by
      obtain_dep ⟨a, c, ha, hc, h⟩ := hs' p hp
      exact (hT p).mpr ⟨a, ha, c, hc, h⟩
    exact (qval_mem_l O hZF hU hP).mpr ⟨s', b, (he s' b).mpr
      ⟨hsK, (hU.proper b hb).1, rfl, hst⟩, hb, hv⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部名称扩张的全分离模式

从源名称的闭支撑中分离出带权子名称，权重同时加强原成员系数并力迫原分离正文。
真值定理在两个方向上给出精确成员刻画。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)

local_alias "E" => extension_l M hZF B R z U
include O hZF hU

section
variable {n : Nat} (φ : UnarySchema n)

private set_predicate Sep_name_row_d / sep_name_row_m (e:assign[n] B R z t a p) in M :=
  ⟪source_sat_l(R, t, a, p) ∧ force_at_sat_l[φ.code.erase] (consₛ(a, e), B, R, z, p)⟫

end

theoremₛ internal_separation_l {n} (φ : UnarySchema n) (η : Env E n) (A : (E).Domain) :
    ∃ C : (E).Domain, ∀ x : (E).Domain,
      x ∈ C ↔ x ∈ A ∧ φ.denote η x := by
  obtain_dep ⟨ρ, hρ⟩ := lift_env_l hZF η
  obtain_dep ⟨t, ht, hA⟩ := value_name_l A
  obtain_dep ⟨S, htS, hS⟩ := ht
  let δ := (((ρ.push t).push B).push R).push z
  let ψ : BinarySchema (n + 4) := {
    code := closedₛ sep_name_row_m φ (fun i => .bound ⟨i.val + 6, by omega⟩)
      (.bound 4) (.bound 3) (.bound 2) (.bound 5) (.bound 1) .newest }
  have hψ a p : ψ.denote δ a p ↔ Source_d M R t a p ∧ Forces_d M B R z φ.code.erase (ρ.push a) p := by
    have read : ψ.denote δ a p ↔ Source_d M R t a p ∧ Forces_d M B R z φ.code.erase
        ⟨fun i => Surface.sp_cons a (fun j => ρ.bound j) i, ((δ.push a).push p).free⟩ p :=
      readₛ sep_name_row_sat_l (hExt := hZF.1) φ ..
    exact env_sp_cons_push_l ρ a ▸ read
  obtain_dep ⟨q, hq, _, he⟩ := name_comp_l M hZF ψ δ B S (fun s hs => ⟨S, hs, hS⟩)
  obtain_dep ⟨C, hC⟩ := name_value_l (R := R) (z := z) (U := U) hq
  refine ⟨C, fun x => ⟨fun hx => ?_, fun ⟨hx, hφ⟩ => ?_⟩⟩
  · obtain_dep ⟨a, p, ha, hp, hax⟩ := (qval_mem_l O hZF hU hC).mp hx
    obtain_dep ⟨_, _, ha⟩ := (he a p).mp ha
    obtain ⟨ha, hφ⟩ := (hψ a p).mp ha
    exact ⟨by balance [source_val_l],
      (UnarySchema.denote_iff φ η x).mpr ((forcing_truth_l O hZF hU φ.code.erase φ.code.closed _ _
        (env_val_push_l hZF hρ hax)).mp ⟨p, hp, hφ⟩)⟩
  · obtain_dep ⟨a, c, ha, hc, hax⟩ := (qval_mem_l O hZF hU hA).mp hx
    obtain_dep ⟨b, hb, hbc, hφb⟩ := force_below_l O hZF hU φ.code.erase φ.code.closed
      (env_val_push_l hZF hρ hax) hc ((UnarySchema.denote_iff φ η x).mp hφ)
    exact (qval_mem_l O hZF hU hC).mpr ⟨a, b, (he a b).mpr
      ⟨(supp_entry_l M hS htS ha).1, (hU.proper b hb).1, (hψ a b).mpr ⟨⟨c, ha, hbc⟩, hφb⟩⟩, hb, hax⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部名称扩张的配对、并集与无穷

有限配对使用对全部泛型统一的规范名称；并集同时加强两层成员的系数。
无穷公理解释地模型的归纳集，不预设内部 ω 等于宿主 ω。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)

local_alias "E" => extension_l M hZF B R z U
include O hZF hU

theoremₛ internal_pair_l (A C : (E).Domain) : ∃ Q : (E).Domain, ∀ x : (E).Domain,
    x ∈ Q ↔ x = A ∨ x = C := by
  obtain_dep ⟨s, hs, hA⟩ := value_name_l A
  obtain_dep ⟨t, ht, hC⟩ := value_name_l C
  obtain_dep ⟨q, hq⟩ := npair_l M hZF B s t
  obtain_dep ⟨Q, hQ⟩ := name_value_l (R := R) (z := z) (U := U) (npair_name_l M hZF hs ht hq)
  exact ⟨Q, by balance [npair_val_l]⟩

theoremₛ internal_union_l (A) : ∃ Q : (E).Domain, ∀ x : (E).Domain,
    x ∈ Q ↔ ∃ y : (E).Domain, y ∈ A ∧ x ∈ y := by
  obtain_dep ⟨t, ht, hA⟩ := value_name_l A
  obtain_dep ⟨S, htS, hS⟩ := ht
  letₛ q := ⟪v ∈ S ×ₖ B | ∃ s p, kpair0_sat_l(v, s, p) ∧
    ∃ a, source_sat_l(R, t, a, p) ∧ source_sat_l(R, a, s, p)⟫
  obtain_dep ⟨_, _, he, Q, hQ⟩ := weighted_kpair_name_l hZF R z U
    (fun s p => ∃ a, Source_d M R t a p ∧ Source_d M R a s p) (fun a ha => ⟨S, ha, hS⟩) hq
  refine ⟨Q, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain_dep ⟨s, p, hs, hp, hsv⟩ := (qval_mem_l O hZF hU hQ).mp hx
    obtain_dep ⟨_, _, a, ha, has⟩ := (he s p).mp hs
    have han : Name_d M B a := ha.elim fun c hc => (name_entry_l M ⟨S, htS, hS⟩ hc.1).1
    obtain_dep ⟨y, hay⟩ := name_value_l (R := R) (z := z) (U := U) han
    exact ⟨y, by balance [source_val_l], by balance [source_val_l]⟩
  · rintro ⟨y, hy, hx⟩
    obtain_dep ⟨a, c, ha, hc, hav⟩ := (qval_mem_l O hZF hU hA).mp hy
    obtain_dep ⟨s, d, hs, hd, hsv⟩ := (qval_mem_l O hZF hU hav).mp hx
    obtain_dep ⟨p, hp, hpc, hpd⟩ := hU.directed c d hc hd
    have hsS := (supp_entry_l M hS (supp_entry_l M hS htS ha).1 hs).1
    exact (qval_mem_l O hZF hU hQ).mpr ⟨s, p, (he s p).mpr
      ⟨hsS, (hU.proper p hp).1, a, ⟨c, ha, hpc⟩, ⟨d, hs, hpd⟩⟩, hp, hsv⟩

theoremₛ check_val_mem_l {b a t} {x y}
    (hc : Check_d M b a t) (hv : Qval_d M B R z U t x) (hb : U b) :
    y ∈ x ↔ ∃ c s, M.mem c a ∧ Check_d M b c s ∧ Qval_d M B R z U s y := by
  have ce := check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hc
  refine ⟨fun hy => ?_, fun ⟨c, s, hca, hcs, hsy⟩ =>
    (qval_mem_l O hZF hU hv).mpr ⟨s, b, (ce s b).mpr ⟨rfl, c, hca, hcs⟩, hb, hsy⟩⟩
  obtain_dep ⟨s, p, hs, _, hsy⟩ := (qval_mem_l O hZF hU hv).mp hy
  obtain_dep ⟨_, c, hca, hcs⟩ := (ce s p).mp hs
  exact ⟨c, s, hca, hcs, hsy⟩

theoremₛ internal_infinity_l : ∃ W : (E).Domain,
    (∃ e : (E).Domain, (∀ x : (E).Domain, ¬ x ∈ e) ∧ e ∈ W) ∧
    ∀ x : (E).Domain, x ∈ W → ∃ s : (E).Domain,
      (∀ y : (E).Domain, y ∈ s ↔ y ∈ x ∨ y = x) ∧ s ∈ W := by
  obtain_dep ⟨b, hb⟩ := hU.inhabited
  have cv a : ∃ t, ∃ x : (E).Domain, Check_d M b a t ∧ Qval_d M B R z U t x := by
    obtain_dep ⟨t, ht, hn, _⟩ := zf_check_l M hZF (hU.proper b hb).1 a
    balance via [name_value_l (R := R) (z := z) (U := U) hn]
  let cm {a t} {x y : (E).Domain} (hc : Check_d M b a t) (hv : Qval_d M B R z U t x) :=
    check_val_mem_l O hZF hU (y := y) hc hv hb
  obtain_dep ⟨I, ⟨e, he, hei⟩, hI⟩ := KP.exists_inductive (ZF.modelsKP hZF)
  obtain_dep ⟨tI, W, hcI, hvI⟩ := cv I
  obtain_dep ⟨te, E', hce, hve⟩ := cv e
  refine ⟨W, ⟨E', fun x hx => ?_, (cm hcI hvI).mpr ⟨e, te, hei, hce, hve⟩⟩, fun x hx => ?_⟩
  · balance [he] via [(cm hce hve).mp hx]
  · obtain_dep ⟨a, ta, hai, hca, hva⟩ := (cm hcI hvI).mp hx
    obtain_dep ⟨s, hsa, hsi⟩ := hI a hai
    obtain_dep ⟨ts, S, hcs, hvs⟩ := cv s
    refine ⟨S, fun y => ⟨fun hy => ?_, ?_⟩, (cm hcI hvI).mpr ⟨s, ts, hsi, hcs, hvs⟩⟩
    · obtain_dep ⟨c, tc, hct, hcc, hvc⟩ := (cm hcs hvs).mp hy
      rcases (hsa c).mp hct with hca' | hEq
      · exact Or.inl ((cm hca hva).mpr ⟨c, tc, hca', hcc, hvc⟩)
      · have heq := hZF.1.eq_of_same_members c a hEq
        subst c
        exact Or.inr (qval_unique_l ((check_unique_l M hZF.1 (check_ind_l M hZF) b a tc ta hcc hca) ▸ hvc) hva)
    · rintro (hy | rfl)
      · obtain_dep ⟨c, tc, hca', hcc, hvc⟩ := (cm hca hva).mp hy
        exact (cm hcs hvs).mpr ⟨c, tc, (hsa c).mpr (Or.inl hca'), hcc, hvc⟩
      · exact (cm hcs hvs).mpr ⟨a, ta, hsa.predecessor_mem, hca, hva⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 地模型内部名称扩张保持原 ZF

逐条核验仓库原公理及全分离、全收集模式。扩张域是内部名称模泛型等价的商，
外部非良基地模型使用同一接口；基础公理由模型内部归纳和泛型性证明。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

attribute [local simp] Formula.satisfies_mem_iff Formula.satisfies_neg_iff
  Formula.satisfies_conj_iff Formula.satisfies_disj_iff Formula.satisfies_imp_iff
  Formula.satisfies_iff_iff Formula.satisfies_forall_iff Formula.satisfies_exists_iff
  Formula.satisfies_subset_iff

/-- 给出原 ZF 模型性，包括任意有限参数的原分离、收集模式。 -/
theoremₛ preserves_zf_l : (E).Models ZF := by
  refine ⟨extension_ext_l O hZF hU, fun s hs => ?_⟩
  rw [SetTheory.Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simpa [Axioms.extensionality, Sentence.ofFormula,
      Formula.satisfies_extensionalEq_iff_eq (extension_ext_l O hZF hU)] using
      (extension_ext_l O hZF hU).eq_of_same_members
  | emptySet =>
    letₛ e := ⟪∅[M]⟫
    obtain_dep ⟨x, hx⟩ := name_value_l (R := R) (z := z) (U := U)
      (name_empty_l M (KP.exists_pair (ZF.modelsKP hZF)) B e he)
    have h : ∃ x : (E).Domain, ∀ y, ¬ (E).mem y x := ⟨x, fun y hy => by
      obtain_dep ⟨s, b, ⟨p, _, hp⟩, _⟩ := (qval_mem_l O hZF hU hx).mp hy
      balance [he]⟩
    simpa [Axioms.emptySet, Sentence.ofFormula] using h
  | foundation =>
    simpa [Axioms.foundation, Sentence.ofFormula] using internal_foundation_l O hZF hU
  | pairing =>
    simpa [Axioms.pairing, Sentence.ofFormula, Formula.satisfies_extensionalEq_iff_eq (extension_ext_l O hZF hU),
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken, extension_l] using internal_pair_l O hZF hU
  | union =>
    simpa [Axioms.union, Sentence.ofFormula, extension_l] using internal_union_l O hZF hU
  | powerSet =>
    simpa [Axioms.powerSet, Sentence.ofFormula, extension_l] using internal_power_l O hZF hU
  | infinity =>
    simpa [Axioms.infinity, Sentence.ofFormula, Formula.satisfies_forallMem_iff,
      Formula.satisfies_extensionalEq_iff_eq (extension_ext_l O hZF hU),
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken, extension_l] using internal_infinity_l O hZF hU
  | separation φ =>
    exact (Formula.satisfies_forallClosure_iff (ℳ := E) f (Axioms.Schema.separationCore φ)).mpr fun b =>
      (Axioms.Schema.separation_sat_iff_d _ φ).mpr (by simpa only [extension_l] using internal_separation_l O hZF hU φ (⟨b, f⟩ : Env E _))
  | collection φ =>
    exact (Formula.satisfies_forallClosure_iff (ℳ := E) f (Axioms.Schema.collectionCore φ)).mpr fun b =>
      (Axioms.Schema.collection_sat_iff_d _ φ).mpr (by simpa only [extension_l] using internal_collection_l O hZF hU φ (⟨b, f⟩ : Env E _))

end YesMetaZFC.Model.Forcing.Internal

/-! ## 反射后外部可数源的名字商仍可数

每个商值都有源模型内的名字代表，因此源载体的外部枚举给出商值的枚举。
此结果供反射中的泛型工厂使用，不断言模型内部 ω 标准或任意内部集合可数。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

theoremₛ extension_countable_l {B R z} {G}
    (s : Nat → M.Domain) (onto : Function.Surjective s) :
    ∃ e : Nat → (extension_l M hZF B R z G).Domain, Function.Surjective e := by
  let E := extension_l M hZF B R z G
  have values n : ∃ y : E.Domain, Name_d M B (s n) → Qval_d M B R z G (s n) y := by
    rcases Classical.em (Name_d M B (s n)) with name | no
    · obtain_dep ⟨y,value⟩ := name_value_l (R := R) (z := z) (U := G) name
      exact ⟨y,fun _ => value⟩
    · obtain ⟨y⟩ := E.nonempty
      exact ⟨y,fun h => (no h).elim⟩
  obtain_dep ⟨e,read⟩ := Classical.axiomOfChoice values
  refine ⟨e,fun y => ?_⟩
  obtain_dep ⟨τ,name,value⟩ := value_name_l y
  obtain ⟨n,rfl⟩ := onto τ
  exact ⟨n,by balance [qval_unique_l, read]⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部名称扩张保持选择公理

在地模型中枚举源名称的闭支撑，把每个非空集合的最早隶属候选收集成加权名称。
稠密性保证每个族成员获得选值，最小指标唯一性保证选择不依赖名称呈现。
最终直接给出仓库原 ZFC 模型接口。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (h : M.Models ZFC) (hU : Generic_d M B R z U)

local_alias "E" => extension_l M (ZFC.models_zf_l h) B R z U
include O h hU

theoremₛ internal_choice_l (A : (E).Domain)
    (hn : ∀ a : (E).Domain, a ∈ A → ∃ x : (E).Domain, x ∈ a)
    (hd : ∀ a : (E).Domain, a ∈ A → ∀ b : (E).Domain, b ∈ A →
      a ≠ b → ¬ ∃ x : (E).Domain, x ∈ a ∧ x ∈ b) :
    ∃ C : (E).Domain, ∀ a : (E).Domain, a ∈ A →
      ∃ x : (E).Domain, (x ∈ C ∧ x ∈ a) ∧
        ∀ y : (E).Domain, (y ∈ C ∧ y ∈ a) → y = x := by
  let hZF := ZFC.models_zf_l h
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨τ, ⟨S, hτS, hS⟩, hA⟩ := value_name_l A
  obtain_dep ⟨κ, F, hκ, hf, hsur⟩ := ZFC.ordinal_enum_l h I S
  letₛ c := ⟪v ∈ S ×ₖ B | ∃ s p, kpair0_sat_l(v, s, p) ∧
    ∃ t, source_sat_l(R, τ, t, p) ∧ min_mem_sat_l(B, R, z, F, κ, p, s, t)⟫
  obtain_dep ⟨_, _, he, C, hC⟩ := weighted_kpair_name_l hZF R z U
    (fun s p => ∃ t, Source_d M R τ t p ∧ Min_mem_d M B R z F κ p s t) (fun s hs => ⟨S, hs, hS⟩) hc
  refine ⟨C, fun a ha => ?_⟩
  obtain_dep ⟨t, b, ht, hb, hta⟩ := (qval_mem_l O hZF hU hA).mp ha
  obtain_dep ⟨y, hy⟩ := hn a ha
  obtain_dep ⟨s, d, hs, _, hsy⟩ := (qval_mem_l O hZF hU hta).mp hy
  have htS := (supp_entry_l M hS hτS ht).1
  obtain_dep ⟨i, hi, his⟩ := hsur s (supp_entry_l M hS htS hs).1
  obtain_dep ⟨q, hq, hm⟩ := (qval_mem_forcing_l O hZF hU hsy hta).mpr hy
  obtain_dep ⟨p, hp, s, hm⟩ := generic_pick_l hZF hU (min_mem_defined_l M hZF.1 B R z F κ t) hq
    (min_mem_dense_l O hZF hκ hi his hm)
  have hsS : M.mem s S := hf.output_mem_of_pairMember hm.choose_spec.2.1
  obtain_dep ⟨x, hsx⟩ := name_value_l (R := R) (z := z) (U := U) (⟨S, hsS, hS⟩ : Name_d M B s)
  obtain_dep ⟨r, hr, hrp, hrb⟩ := hU.directed p b hp hb
  have hr' := hU.proper r hr
  have hmr := min_mem_lower_l O F κ s t p r (hU.proper p hp).1 ⟨hr'.1, hr'.2, hrp⟩ hm
  have hxC := (qval_mem_l O hZF hU hC).mpr ⟨s, r, (he s r).mpr
    ⟨hsS, hr'.1, t, ⟨b, ht, hrb⟩, hmr⟩, hr, hsx⟩
  have hxa := (qval_mem_forcing_l O hZF hU hsx hta).mp ⟨r, hr, hmr.choose_spec.2.2.1⟩
  refine ⟨x, ⟨hxC, hxa⟩, fun y ⟨hyC, hya⟩ => ?_⟩
  obtain_dep ⟨v, q, hv, hq, hvy⟩ := (qval_mem_l O hZF hU hC).mp hyC
  obtain_dep ⟨_, _, w, hw, hmw⟩ := (he v q).mp hv
  have hwN : Name_d M B w := hw.elim fun d hd => (name_entry_l M ⟨S, hτS, hS⟩ hd.1).1
  obtain_dep ⟨a', hwa⟩ := name_value_l (R := R) (z := z) (U := U) hwN
  have ha'A := source_val_l O hZF hU hA hwa hw hq
  have hya' := (qval_mem_forcing_l O hZF hU hvy hwa).mp ⟨q, hq, hmw.choose_spec.2.2.1⟩
  have haa : a' = a := Classical.byContradiction fun hn => hd a' ha'A a ha hn ⟨y, hya', hya⟩
  subst a'
  exact min_mem_unique_l O hZF hU hκ hf hq hr hvy hsx hwa hta hmw hmr

theoremₛ internal_choice_axiom_l : (E).SatisfiesSentence Axioms.choice := by
  rw [SetTheory.Structure.satisfiesSentence_iff]
  intro f
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_conj_iff, Formula.extensionalNe, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq (extension_ext_l O (ZFC.models_zf_l h) hU),
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  intro A ⟨hn, hd⟩
  balance [internal_choice_l]

/-- 一次调用获得内部泛型扩张的全部原 ZFC 公理与模式；名称域非空性自动构造。 -/
theoremₛ preserves_zfc_l : (extension_l M (ZFC.models_zf_l h) B R z U).Models ZFC := by
  have hE := preserves_zf_l O (ZFC.models_zf_l h) hU
  refine ⟨hE.1, fun s hs => ?_⟩
  cases hs <;> first | balance [hE.2] | balance [internal_choice_axiom_l]

omit O h hU in
/-- 实际小图地模型和二元布尔主泛型滤子，直接实例化完整 ZFC 保持端点。 -/
theoremₛ two_extension_zfc_l :
    (extension_l SmallGraph.sg_structure (ZFC.models_zf_l SmallGraph.sg_project_zfc)
      two_conditions_l two_relation_l two_zero_l two_filter_l).Models ZFC :=
  preserves_zfc_l two_cond_order_l SmallGraph.sg_project_zfc two_generic_l

end YesMetaZFC.Model.Forcing.Internal
