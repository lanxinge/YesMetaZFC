import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Matrix

/-! # 地面矩阵的实际集合编码及树干坐标 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

variable {B C W D κ X : M.Domain}

/-- 以两次 Kuratowski 配对读回一个实际的三元分离表。 -/
theoremₛ table_l (z : M.Models ZF) {P : M.Domain → M.Domain → M.Domain → Prop}
    (prod : ∀ u, M.mem u D ↔ ∃ i, M.mem i κ ∧ ∃ x, M.mem x X ∧ KPair_d M u i x)
    (carrier : ∀ t, M.mem t W ↔ M.mem t B ∨ M.mem t D)
    (rel : ∀ Q u, Entry_d M Q u C ↔ M.mem Q W ∧ M.mem u W ∧
      M.mem Q B ∧ M.mem u D ∧ ∃ i x, KPair_d M u i x ∧ P Q i x) (Q i x : M.Domain) :
    Lc_val_d M C Q i x ↔ M.mem Q B ∧ M.mem i κ ∧ M.mem x X ∧ P Q i x := by
  constructor
  · rintro ⟨v, p, h⟩
    obtain ⟨_, _, b, m, j, y, c, a⟩ := (rel Q v).mp h
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M p c
    obtain ⟨j, t, y, g, d⟩ := (prod v).mp m
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M p d
    exact ⟨b, t, g, a⟩
  · rintro ⟨b, hi, hx, a⟩
    obtain ⟨v, c⟩ := (kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))).total i x
    have m := (prod v).mpr ⟨i, hi, x, hx, c⟩
    exact ⟨v, c, (rel Q v).mpr ⟨(carrier Q).mpr (Or.inl b), (carrier v).mpr (Or.inr m),
      b, m, i, x, c, a⟩⟩

variable (I : kpair_convention_l.Interpretation M)
set_predicate Lb_digit_d / lb_digit_m (Q i x) in M using I :=
  ⟪∃ s, Lt_at_d(Q, s) ∧ Formula.satisfies_orderedPairMem_iff(i, x, s)⟫

variable {I} {ω J F : M.Domain}
namespace Site
variable (L : Site I ω J F B)
include L

theoremₛ branch_table_l :
    ∃ C, ∀ Q i x, Lc_val_d M C Q i x ↔ M.mem Q B ∧ M.mem i ω ∧ M.mem x ω ∧ Lb_digit_d I Q i x := by
  have z := L.zf
  let K := kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))
  letₛ D := ⟪ω × ω⟫ using K
  letₛ C := ⟪Q, u ∈ (B ∪ D as W) | Q ∈ B ∧ u ∈ D ∧
    ∃ i x, kpair_sat_l(u, i, x) ∧ Lb_digit_d[I](Q, i, x)⟫ using K with hC, g
  exact ⟨C, table_l z (P := Lb_digit_d I) hD hW g⟩

/-- 从任意内部长度的树干出发，每个不短于树干的内部层都有节点。 -/
theoremₛ level_l {P s m} (b : M.mem P B) (r : Lt_at_d M P s) (d : M.IsDomainOf I m s) :
    ∀ n, M.mem n ω → m ⊑ n → ∃ t, M.mem t P ∧ M.IsDomainOf I n t := by
  have z := L.zf
  obtain ⟨m', hm, f⟩ := (L.seq s).mp (L.node_l b r.1)
  have eq := f.2.1.eq L.ext d
  subst m'
  apply L.nat.induction (fun n => m ⊑ n → ∃ t, M.mem t P ∧ M.IsDomainOf I n t)
  · letₛ A := ⟪n ∈ ω | m ⊆ n → ∃ t ∈ P, Formula.satisfies_isDomain_iff(n, t)⟫ using I
    exact ⟨A, hA⟩
  · intro o e h
    have oe : o ⊑ m := fun i hi => (e i hi).elim
    exact ⟨s, r.1, sub_eq_l L.ext h oe ▸ d⟩
  · intro i hi prev j step le
    rcases ord_cases_l L.ord hm hi with mi | im
    · obtain ⟨t, h, g⟩ := prev mi
      obtain ⟨A, _, a⟩ := L.ideal.1.2.1
      obtain ⟨_, _, _, v, y, c⟩ := L.split_l b h a
      obtain ⟨n, _, w⟩ := (L.seq _).mp (L.node_l b y)
      have si := L.end_len_l g w.2.1 c
      have e := L.ext.eq_of_same_members n j (fun x => (si x).trans (step x).symm)
      exact ⟨v, y, e ▸ w.2.1⟩
    · have jm : j ⊑ m := by
        intro x hx
        rcases (step x).mp hx with e | e
        · exact (L.ord.mem hm).transitive i im x e
        · exact L.ext.eq_of_same_members x i e ▸ im
      exact ⟨s, r.1, sub_eq_l L.ext le jm ▸ d⟩

theoremₛ digit_down_l {P Q i x} (c : M.mem Q B)
    (e : Q ⊑ P) (h : Lb_digit_d I P i x) : Lb_digit_d I Q i x := by
  obtain ⟨s, a, v⟩ := h
  obtain ⟨t, r⟩ := L.at_l c
  exact ⟨t, r, lift_entry_l (a.2 t (e t r.1)) v⟩

theoremₛ digit_unique_l {P i x y} (b : M.mem P B) (h : Lb_digit_d I P i x)
    (g : Lb_digit_d I P i y) : x = y := by
  obtain ⟨s, r, v⟩ := h
  obtain ⟨t, q, w⟩ := g
  obtain rfl := at_unique_l L.ext r q
  exact (L.node_fn_l (L.node_l b r.1)).2 i x y v w

theoremₛ digit_regular_l {P i x} (b : M.mem P B) (hi : M.mem i ω) (hx : M.mem x ω)
    (dense : ∀ S, M.mem S B → S ⊑ P → ∃ Q, M.mem Q B ∧ Q ⊑ S ∧ Lb_digit_d I Q i x) :
    Lb_digit_d I P i x := by
  obtain ⟨s, r⟩ := L.at_l b
  obtain ⟨m, hm, f⟩ := (L.seq _).mp (L.node_l b r.1)
  rcases ord_cases_l L.ord hm hi with mi | im
  · obtain ⟨t, v, d⟩ := L.level_l b r f.2.1 i hi mi
    obtain ⟨A, h, a⟩ := L.free x hx
    obtain ⟨k, _, n, u, g, c⟩ := L.split_l b v h
    obtain ⟨Q, q, w, cut⟩ := L.cut_l b g
    obtain ⟨S, y, l, z⟩ := dense Q q (fun i m => ((cut i).mp m).1)
    have ke : Lb_digit_d I Q i k := ⟨u, w, L.end_digit_l d c⟩
    exact (n ((a k).mpr (L.digit_unique_l y (L.digit_down_l y l ke) z))).elim
  · obtain ⟨y, _, e⟩ := f.2.2 i im
    obtain ⟨Q, q, l, g⟩ := dense P b (sub_refl_l _)
    have yx := L.digit_unique_l q (L.digit_down_l q l ⟨s, r, e⟩) g
    exact ⟨s, r, yx ▸ e⟩

variable (g : ∀ Q i x, Lc_val_d M C Q i x ↔
  M.mem Q B ∧ M.mem i ω ∧ M.mem x ω ∧ Lb_digit_d I Q i x)
include g

theoremₛ branch_old_l {P n} (hn : M.mem n ω) : Lv_old_d M B C P n := by
  intro Q q _
  obtain ⟨s, r⟩ := L.at_l q
  obtain ⟨m, hm, f⟩ := (L.seq s).mp (L.node_l q r.1)
  have aux {V t j} (b : M.mem V B) (a : Lt_at_d M V t) (e : M.IsDomainOf I j t) (l : n ⊑ j) :
      Lc_dec_d M C V n := by
    intro i hi
    obtain ⟨x, v⟩ := (e i).mp (l i hi)
    obtain ⟨_, _, u⟩ := (L.seq _).mp (L.node_l b a.1)
    exact ⟨x, (g _ _ _).mpr ⟨b, L.ord.transitive n hn i hi, u.output_mem_of_pairMember v, t, a, v⟩⟩
  rcases ord_cases_l L.ord hn hm with le | lt
  · exact ⟨Q, q, sub_refl_l _, aux q r f.2.1 le⟩
  · obtain ⟨t, m, d⟩ := L.level_l q r f.2.1 n hn ((L.ord.mem hn).transitive _ lt)
    obtain ⟨V, b, a, e⟩ := L.cut_l q m
    exact ⟨V, b, fun u h => ((e u).mp h).1, aux b a d (sub_refl_l _)⟩

/-- 每个条件都迫使树干并为新函数。每个模型内部的真初始段仍是旧的。 -/
theoremₛ branch_fresh_l {P} (m : M.mem P B) : Lv_fresh_d M B ω ω C P := by
  refine ⟨⟨m, ?_, ?_⟩, fun _ h => L.branch_old_l g h, ?_⟩
  · intro T _ Q q d i x e
    obtain ⟨_, u, v, y⟩ := (g _ _ _).mp e
    exact (g _ _ _).mpr ⟨q, u, v, L.digit_down_l q d y⟩
  · intro T b _
    refine ⟨fun i x h => ⟨((g _ _ _).mp h).2.1, ((g _ _ _).mp h).2.2.1⟩, ?_, ?_, ?_⟩
    · intro i x y h w
      exact L.digit_unique_l b ((g _ _ _).mp h).2.2.2 ((g _ _ _).mp w).2.2.2
    · intro i h
      obtain ⟨j, s, jw⟩ := L.nat.1.2 i h
      obtain ⟨R, r, d, e⟩ := L.branch_old_l g (P := T) jw T b (sub_refl_l _)
      exact ⟨R, r, d, e i (succ_mem_l s)⟩
    · intro i h x n u
      refine (g _ _ _).mpr ⟨b, h, n, L.digit_regular_l b h n ?_⟩
      intro S y v
      obtain ⟨Q, q, d, a⟩ := u S y v
      exact ⟨Q, q, d, ((g _ _ _).mp a).2.2.2⟩
  · intro T b _ d
    obtain ⟨s, r⟩ := L.at_l b
    obtain ⟨n, hn, f⟩ := (L.seq s).mp (L.node_l b r.1)
    obtain ⟨x, h⟩ := d n hn
    obtain ⟨_, _, _, t, a, v⟩ := (g _ _ _).mp h
    obtain rfl := at_unique_l L.ext r a
    exact KP.mem_irrefl_d L.kp n (f.input_mem_of_pairMember v)

omit g in
/-- 原地模型内部的矩阵谱，不要求外部已经有泛型。 -/
theoremₛ spectrum_l (reg : M.IsRegularCardinal I κ) :
    Lv_spectrum_d M B κ ↔ κ = ω := by
  constructor
  · intro h
    exact (L.omega_or_lt_l reg).resolve_right fun lt => L.no_fresh_l reg lt h
  · rintro rfl
    obtain ⟨C, c⟩ := L.branch_table_l
    exact ⟨_, C, F, L.ord, L.branch_fresh_l c L.full_l⟩

end Site

end YesMetaZFC.Model.Forcing.Internal.Laver
