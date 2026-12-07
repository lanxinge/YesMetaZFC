import YesMetaZFC.Model.Forcing.Truth.Truth
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部可定义加权名称构造

在模型内的名称族与条件集的笛卡尔积上分离实际关系公式。所有成员的名称性来自
已证明的内部名称递归刻画；公式的参数和布尔条件通过显式代入传递。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

noncomputable def force_at_m {n m} (φ : Formula 1 n) (e : Fin n → Term m) (B R z p : Term m) : Formula 1 m :=
  (force_code_m φ).bind (Fin.cases p (Fin.cases z (Fin.cases R (Fin.cases B e))))

@[simp] theorem force_at_closed_l {n m} (φ : Formula 1 n) (e : Fin n → Term m) (B R z p : Term m)
    (hφ : φ.FreeClosed) (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = [])
    (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hp : p.freeSupport = []) :
    (force_at_m φ e B R z p).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr (force_code_closed_l φ hφ)
  exact Fin.cases hp (Fin.cases hz (Fin.cases hR (Fin.cases hB he)))

theorem force_at_sat_l {M : SetTheory.Structure.{u}} {n m} (φ : Formula 1 n) (ρ : Env M m)
    (e : Fin n → Term m) (B R z p : Term m) :
    Formula.satisfies ρ (force_at_m φ e B R z p) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ ⟨fun i => (e i).eval ρ, ρ.free⟩ (p.eval ρ) := by
  rw [force_at_m, Formula.satisfies_bind]
  have he : Definitional.Env.substitute ρ
      (Fin.cases p (Fin.cases z (Fin.cases R (Fin.cases B e)))) =
      fenv_l (⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M n) (B.eval ρ) (R.eval ρ) (z.eval ρ) (p.eval ρ) := by
    rw [Env.mk.injEq]
    constructor
    · funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))) i
    · rfl
  rw [he]
  rfl

section
variable {M : YesMetaZFC.SetTheory.Structure} {n : Nat} (φ : Formula 1 n)

/-- 对全部正条件的力迫规格仍是一条带有限参数的原公式。 -/
set_predicate force_all_native_d / force_all_m (e:assign[n] B R z) in M satisfies force_all_shape_l :=
  ⟪∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) → force_at_sat_l[φ] (e, B, R, z, p)⟫

end

@[simp] theorem force_all_closed_l {n m} (φ : Formula 1 n) (e : Fin n → Term m) (B R z : Term m)
    (hφ : φ.FreeClosed) (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = [])
    (hR : R.freeSupport = []) (hz : z.freeSupport = []) : (force_all_m φ e B R z).FreeClosed := by
  simp only [force_all_m]
  exact ⟨⟨rfl, by simpa using hB⟩,
    (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, by simpa using hz⟩,
    force_at_closed_l _ _ _ _ _ _ hφ (fun i => by simpa using he i)
      (by simpa using hB) (by simpa using hR) (by simpa using hz) rfl⟩

theorem force_all_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n m}
    (φ : Formula 1 n) (ρ : Env M m) (e : Fin n → Term m) (B R z : Term m) :
    Formula.satisfies ρ (force_all_m φ e B R z) ↔ ∀ p, M.mem p (B.eval ρ) → p ≠ z.eval ρ →
      Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ ⟨fun i => (e i).eval ρ, ρ.free⟩ p := by
  simp only [force_all_m, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq hE,
    force_at_sat_l, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

theorem args_cons_l {M : SetTheory.Structure.{u}} {n m} (ρ : Env M m) (t : Term m) (e : Fin n → Term m) :
    (⟨fun i : Fin (n + 1) => (Fin.cases t e i : Term m).eval ρ, ρ.free⟩ : Env M (n + 1)) =
      (⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M n).push (t.eval ρ) := by
  rw [Env.mk.injEq]
  exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩

section
variable {M : YesMetaZFC.SetTheory.Structure} {n : Nat} (φ : UnarySchema n)

/-- 在同一条件上，若某个名称满足正文，则候选名称也满足正文。 -/
set_predicate witness_native_d / witness_m (e:assign[n] B R z p t) in M satisfies witness_shape_l :=
  ⟪name_sat_l(B, t) ∧ (∀ x, (name_sat_l(B, x) ∧ force_at_sat_l[φ.code.erase] (consₛ(x, e), B, R, z, p)) →
    force_at_sat_l[φ.code.erase] (consₛ(t, e), B, R, z, p))⟫

end

@[simp] theorem witness_closed_l {n m} (φ : UnarySchema n) (e : Fin n → Term m) (B R z p t : Term m)
    (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = []) (hR : R.freeSupport = [])
    (hz : z.freeSupport = []) (hp : p.freeSupport = []) (ht : t.freeSupport = []) :
    (witness_m φ e B R z p t).FreeClosed := by
  have hc (s : Term (m+1)) (hs : s.freeSupport = []) : ∀ i : Fin (n+1),
      (Fin.cases s (fun i => (e i).weaken) i : Term (m+1)).freeSupport = [] :=
    Fin.cases hs (fun i => by simpa using he i)
  have hn := hc .newest rfl
  have hv := hc t.weaken (by simpa using ht)
  simp only [witness_m, Definitional.Formula.FreeClosed]
  refine ⟨name_m_freeClosed _ _ hB ht, ⟨name_m_freeClosed _ _ (by simpa using hB) rfl, ?_⟩, ?_⟩
  · exact force_at_closed_l _ _ _ _ _ _ φ.code.closed hn (by simpa using hB) (by simpa using hR)
      (by simpa using hz) (by simpa using hp)
  · exact force_at_closed_l _ _ _ _ _ _ φ.code.closed hv (by simpa using hB) (by simpa using hR)
      (by simpa using hz) (by simpa using hp)

theorem witness_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n m}
    (φ : UnarySchema n) (ρ : Env M m) (e : Fin n → Term m) (B R z p t : Term m) :
    Formula.satisfies ρ (witness_m φ e B R z p t) ↔
      Name_d M (B.eval ρ) (t.eval ρ) ∧ ∀ v, Name_d M (B.eval ρ) v →
        Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ.code.erase
          ((⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M n).push v) (p.eval ρ) →
        Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ.code.erase
          ((⟨fun i => (e i).eval ρ, ρ.free⟩ : Env M n).push (t.eval ρ)) (p.eval ρ) := by
  simp only [witness_m, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, name_sat_l M hE, force_at_sat_l, Surface.sp_cons, args_cons_l,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun h hn hv => h ⟨hn, hv⟩, fun h ⟨hn, hv⟩ => h hn hv⟩

variable (M : SetTheory.Structure.{u})

set_predicate Source_d / source_m (R t s p) in M :=
  ⟪∃ b, entry_sat_l(s, b, t) ∧ entry_sat_l(p, b, R)⟫


theorem source_val_l {M : SetTheory.Structure.{u}} {B R z : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
    {s t p} {x y : Name_quot_l M B R z U} (ht : Qval_d M B R z U t x) (hs : Qval_d M B R z U s y)
    (h : Source_d M R t s p) (hp : U p) : y ∈ x := by
  obtain_dep ⟨b, hb, hpb⟩ := h
  have hn : Name_d M B t := qval_name_l ht
  exact (qval_mem_l O hZF hU ht).mpr ⟨s, b, hb, hU.upward p b hp (name_entry_l M hn hb).2 hpb, hs⟩

/-- 给定候选子名的集合，在其与条件集的乘积中分离实际权表。 -/
theorem name_rows_l (kp : M.Models KP) (sep : Sep_schema_d M) {n} (φ : BinarySchema n)
    (ρ : Env M n) (B S : M.Domain) :
    ∃ t, (∀ q, M.mem q t ↔ ∃ s b, M.mem s S ∧ M.mem b B ∧ KPair_d M q s b ∧ φ.denote ρ s b) ∧
      ∀ s b, Entry_d M s b t ↔ M.mem s S ∧ M.mem b B ∧ φ.denote ρ s b := by
  let I := kpair_interpretation_l M kp.1 (KP.exists_pair kp)
  obtain_dep ⟨P, hP⟩ := KP.kprod_exists_l kp S B
  obtain_dep ⟨t, ht⟩ := sep (UnarySchema.relationMember kpair_convention_l φ) ρ P
  have hm q : M.mem q t ↔ ∃ s b, M.mem s S ∧ M.mem b B ∧ KPair_d M q s b ∧ φ.denote ρ s b := by
    rw [ht q, hP q, Formula.satisfies_relationMember_iff I φ ρ q]
    constructor
    · rintro ⟨⟨s, hs, b, hb, hq⟩, a, c, hq', hφ⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
      exact_pack ⟨s, b, hs, hb, hq, hφ⟩
    · rintro ⟨s, b, hs, hb, hq, hφ⟩
      exact ⟨⟨s, hs, b, hb, hq⟩, s, b, hq, hφ⟩
  refine ⟨t, hm, fun s b => ⟨?_,?_⟩⟩
  · rintro ⟨q, hq, hqt⟩
    obtain_dep ⟨a, c, ha, hc, hq', hφ⟩ := (hm q).mp hqt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
    exact ⟨ha, hc, hφ⟩
  · rintro ⟨hs, hb, hφ⟩
    obtain_dep ⟨q, hq⟩ := I.total s b
    exact ⟨q, hq, (hm q).mpr ⟨s, b, hs, hb, hq, hφ⟩⟩

/-- 精确加权分离；源集只须逐个包含内部名称，不要求它本身是闭支撑。 -/
theorem name_comp_l (hZF : M.Models ZF) {n} (φ : BinarySchema n) (ρ : Env M n)
    (B S : M.Domain) (hS : ∀ s, M.mem s S → Name_d M B s) :
    ∃ t, Name_d M B t ∧
      (∀ q, M.mem q t ↔ ∃ s b, M.mem s S ∧ M.mem b B ∧ KPair_d M q s b ∧ φ.denote ρ s b) ∧
      ∀ s b, Entry_d M s b t ↔ M.mem s S ∧ M.mem b B ∧ φ.denote ρ s b := by
  obtain_dep ⟨t,hm,he⟩ := name_rows_l M (ZF.modelsKP hZF) (ZF.separates_l hZF) φ ρ B S
  refine ⟨t,(name_unfold_l M (name_ops_l M hZF) B t).mpr ?_,hm,he⟩
  intro q hq
  obtain_dep ⟨s,b,hs,hb,hq,_⟩ := (hm q).mp hq
  exact ⟨s,b,hq,hb,hS s hs⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 不依赖泛型的规范名称配对

每个子名称都配上全部条件作为权重，因而同一个名称在所有泛型下解释为配对。
原模型内的配对名称本身唯一，供两步名称的递归转换使用。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Npair_d / npair_m (B a b t) in M :=
  ⟪∀ v, v ∈ t ↔ (∃ p, p ∈ B ∧ (kpair_sat_l(v, a, p) ∨ kpair_sat_l(v, b, p)))⟫


set_predicate Nkpair_d / nkpair_m (B a b t) in M :=
  ⟪∃ s v, npair_sat_l(B, a, a, s) ∧ npair_sat_l(B, a, b, v) ∧ npair_sat_l(B, s, v, t)⟫


theorem npair_weak_l (kp : M.Models KP) (B a b : M.Domain) : ∃ t, Npair_d M B a b t := by
  obtain_dep ⟨D,hD⟩ := KP.exists_pair kp a b
  obtain_dep ⟨t,ht⟩ := KP.kprod_exists_l kp D B
  refine ⟨t, fun v => (ht v).trans ?_⟩
  constructor
  · rintro ⟨s, hs, p, hp, hv⟩
    exact ⟨p, hp, ((hD s).mp hs).elim (fun he => Or.inl (he ▸ hv)) (fun he => Or.inr (he ▸ hv))⟩
  · rintro ⟨p, hp, hv | hv⟩
    · exact ⟨a, (hD a).mpr (Or.inl rfl), p, hp, hv⟩
    · exact ⟨b, (hD b).mpr (Or.inr rfl), p, hp, hv⟩

theorem npair_l (hZF : M.Models ZF) (B a b : M.Domain) : ∃ t, Npair_d M B a b t :=
  npair_weak_l M (ZF.modelsKP hZF) B a b

theorem npair_unique_l (hE : Extensional M) {B a b s t} (hs : Npair_d M B a b s)
    (ht : Npair_d M B a b t) : s = t := hE.eq_of_same_members s t (fun v => (hs v).trans (ht v).symm)

theorem nkpair_l (hZF : M.Models ZF) (B a b : M.Domain) : ∃ t, Nkpair_d M B a b t := by
  obtain_dep ⟨s, hs⟩ := npair_l M hZF B a a
  obtain_dep ⟨v, hv⟩ := npair_l M hZF B a b
  obtain_dep ⟨t, ht⟩ := npair_l M hZF B s v
  exact_pack ⟨t, s, v, hs, hv, ht⟩

theorem nkpair_unique_l (hE : Extensional M) {B a b s t} (hs : Nkpair_d M B a b s)
    (ht : Nkpair_d M B a b t) : s = t := by
  obtain_dep ⟨c, d, hc, hd, hs⟩ := hs
  obtain_dep ⟨e, f, he, hf, ht⟩ := ht
  have heq := npair_unique_l M hE hc he
  have hfq := npair_unique_l M hE hd hf
  subst e; subst f
  exact npair_unique_l M hE hs ht

theorem npair_name_weak_l (kp : M.Models KP) {B a b t} (ha : Name_d M B a) (hb : Name_d M B b)
    (ht : Npair_d M B a b t) : Name_d M B t := by
  let hP := KP.exists_pair kp
  let hU := KP.exists_union kp
  obtain_dep ⟨W, haW, hbW, hW⟩ := name_support_l M hP hU ha hb
  apply name_adjoin_l M hP hU hW
  intro v hv
  obtain ⟨p, hp, hv | hv⟩ := (ht v).mp hv
  · exact ⟨a, p, hv, haW, hp⟩
  · exact ⟨b, p, hv, hbW, hp⟩

theorem npair_name_l (hZF : M.Models ZF) {B a b t} (ha : Name_d M B a) (hb : Name_d M B b)
    (ht : Npair_d M B a b t) : Name_d M B t :=
  npair_name_weak_l M (ZF.modelsKP hZF) ha hb ht

theorem nkpair_name_l (hZF : M.Models ZF) {B a b t} (ha : Name_d M B a) (hb : Name_d M B b)
    (ht : Nkpair_d M B a b t) : Name_d M B t := by
  obtain_dep ⟨s, v, hs, hv, ht⟩ := ht
  exact npair_name_l M hZF (npair_name_l M hZF ha ha hs) (npair_name_l M hZF ha hb hv) ht

theorem npair_entry_l (hE : Extensional M) (hP : ∀ a b, ∃ t, Pair_d M t a b) {B a b t}
    (ht : Npair_d M B a b t) (s p) : Entry_d M s p t ↔ M.mem p B ∧ (s = a ∨ s = b) := by
  constructor
  · rintro ⟨v, hv, hvt⟩
    obtain ⟨q, hq, h | h⟩ := (ht v).mp hvt
    · have he := kpair_injective_l M hv h
      exact ⟨he.2.symm ▸ hq, Or.inl he.1⟩
    · have he := kpair_injective_l M hv h
      exact ⟨he.2.symm ▸ hq, Or.inr he.1⟩
  · rintro ⟨hp, hs⟩
    obtain_dep ⟨v, hv⟩ := (kpair_interpretation_l M hE hP).total s p
    exact ⟨v, hv, (ht v).mpr ⟨p, hp, hs.elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr (h ▸ hv))⟩⟩

/-- 非空条件集上，配对名称的两个分量都是名称。 -/
theorem npair_components_l (hE : Extensional M) (hP : ∀ a b, ∃ t, Pair_d M t a b)
    {B a b t p} (hp : M.mem p B) (ht : Name_d M B t) (h : Npair_d M B a b t) :
    Name_d M B a ∧ Name_d M B b := by
  exact ⟨(name_entry_l M ht ((npair_entry_l M hE hP h a p).mpr ⟨hp, Or.inl rfl⟩)).1,
    (name_entry_l M ht ((npair_entry_l M hE hP h b p).mpr ⟨hp, Or.inr rfl⟩)).1⟩

theorem nkpair_components_l (hE : Extensional M) (hP : ∀ a b, ∃ t, Pair_d M t a b)
    {B a b t p} (hp : M.mem p B) (ht : Name_d M B t) (h : Nkpair_d M B a b t) :
    Name_d M B a ∧ Name_d M B b := by
  obtain_dep ⟨s, v, _, hv, h⟩ := h
  exact npair_components_l M hE hP hp (npair_components_l M hE hP hp ht h).2 hv

variable {M} {B R z : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

theorem npair_val_l {a b t} {x y v : (E).Domain} (ht : Npair_d M B a b t)
    (ha : Qval_d M B R z U a x) (hb : Qval_d M B R z U b y) (hv : Qval_d M B R z U t v) :
    Pair_d E v x y := by
  intro c
  constructor
  · intro hc
    obtain_dep ⟨s, p, hsp, _, hsc⟩ := (qval_mem_l O hZF hU hv).mp hc
    obtain_dep ⟨_, he⟩ := (npair_entry_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) ht s p).mp hsp
    exact he.elim (fun e => Or.inl (qval_unique_l (e ▸ hsc) ha)) (fun e => Or.inr (qval_unique_l (e ▸ hsc) hb))
  · rintro (rfl | rfl) <;> obtain_dep ⟨p, hp⟩ := hU.inhabited
    · exact (qval_mem_l O hZF hU hv).mpr ⟨a, p,
        (npair_entry_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) ht a p).mpr ⟨(hU.proper p hp).1, Or.inl rfl⟩, hp, ha⟩
    · exact (qval_mem_l O hZF hU hv).mpr ⟨b, p,
        (npair_entry_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) ht b p).mpr ⟨(hU.proper p hp).1, Or.inr rfl⟩, hp, hb⟩

theorem nkpair_val_l {a b t} {x y v : (E).Domain} (ht : Nkpair_d M B a b t)
    (ha : Qval_d M B R z U a x) (hb : Qval_d M B R z U b y) (hv : Qval_d M B R z U t v) :
    KPair_d E v x y := by
  obtain_dep ⟨s, u, hs, hu, ht⟩ := ht
  obtain_dep ⟨c, hc⟩ := name_value_l (R := R) (z := z) (U := U) (npair_name_l M hZF (qval_name_l ha) (qval_name_l ha) hs)
  obtain_dep ⟨d, hd⟩ := name_value_l (R := R) (z := z) (U := U) (npair_name_l M hZF (qval_name_l ha) (qval_name_l hb) hu)
  have hc' := npair_val_l O hZF hU hs ha ha hc
  exact ⟨c, d, fun z => (hc' z).trans ⟨fun h => h.elim id id, Or.inl⟩, npair_val_l O hZF hU hu ha hb hd,
    npair_val_l O hZF hU ht hc hd hv⟩

end YesMetaZFC.Model.Forcing.Internal
