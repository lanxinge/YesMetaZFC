import YesMetaZFC.Model.SetTheory.Relations.NumericExistentialRule
import YesMetaZFC.Model.SetTheory.Relations.NumericRows

section _merged_0_NumericTaggedRule
/-! # 把带标签的有限读数编到同一张实数表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 守卫使用原任务的坐标与参数。每次查读指定标签、键及保存读值的坐标。 -/
structure Nr_tpl (n m r : Nat) where
  guard : Formula 1 (n+m)
  closed : guard.FreeClosed
  bounded : guard.IsDelta0
  tag : Fin r → Fin (n+m)
  key : Fin r → Fin (n+m)
  value : Fin r → Fin n

private noncomputable def nr_coord_all_m {r d} (φ : Fin r → Formula 1 d) : List (Fin r) → Formula 1 d
  | [] => .truth
  | j :: js => .conj (φ j) (nr_coord_all_m φ js)

private theorem nr_coord_all_delta_l {r d} {φ : Fin r → Formula 1 d}
    (all : ∀ j, (φ j).IsDelta0) (js : List (Fin r)) : (nr_coord_all_m φ js).IsDelta0 := by
  induction js with
  | nil => exact .truth
  | cons j _ ih => exact .conj (all j) ih

private theorem nr_coord_all_closed_l {r d} {φ : Fin r → Formula 1 d}
    (all : ∀ j, (φ j).FreeClosed) (js : List (Fin r)) : (nr_coord_all_m φ js).FreeClosed := by
  induction js with
  | nil => trivial
  | cons j _ ih => exact ⟨all j,ih⟩

private theorem nr_coord_all_sat_l {r d} (ρ : Env M d) (φ : Fin r → Formula 1 d) (js : List (Fin r)) :
    Formula.satisfies ρ (nr_coord_all_m φ js) ↔ ∀ j ∈ js, Formula.satisfies ρ (φ j) := by
  induction js with
  | nil => simp only [nr_coord_all_m,Formula.satisfies_truth_iff,List.not_mem_nil,false_implies,implies_true]
  | cons j js ih =>
    rw [nr_coord_all_m,Formula.satisfies_conj_iff,ih]
    exact ⟨fun ⟨h,hs⟩ i hi => (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ h) (hs i),
      fun h => ⟨h j (.head _),fun i hi => h i (.tail _ hi)⟩⟩

private noncomputable def nr_tpl_slot_m (n m r : Nat) : Fin (n+m) → Term ((r+n)+(m+2)) :=
  Fin.addCases (fun i => .bound ((i.natAdd r).castAdd (m+2)))
    (fun i => .bound ((i.succ.succ).natAdd (r+n)))

private noncomputable def nr_tpl_coord_m {n m r} (g : Nr_tpl n m r) (j : Fin r) : Formula 1 ((r+n)+(m+2)) :=
  let t := nr_tpl_slot_m n m r
  nr_tag_coord_m (.bound ((0 : Fin (m+2)).natAdd (r+n))) (.bound ((1 : Fin (m+2)).natAdd (r+n)))
    (t (g.tag j)) (t (g.key j)) (.bound ((j.castAdd n).castAdd (m+2)))

/-- 为每次带标签读取添加一个数字坐标见证，并保留原守卫。 -/
noncomputable def Nr_tpl.rule_m {n m r} (g : Nr_tpl n m r) (A k : M.Domain) (a : Fin m → M.Domain) : Af_rule M :=
  let a' : Fin (m+2) → M.Domain := Fin.cases A (Fin.cases k a)
  let t := nr_tpl_slot_m n m r
  have tc i : (t i).freeSupport = [] := by
    refine Fin.addCases (motive := fun j => (t j).freeSupport = []) ?_ ?_ i
    · intro j
      simp only [t,nr_tpl_slot_m,Fin.addCases_left]
      rfl
    · intro j
      simp only [t,nr_tpl_slot_m,Fin.addCases_right]
      rfl
  { arity := r+n
    parameters := m+2
    carrier := A
    args := a'
    guard := .conj (g.guard.bind t) (nr_coord_all_m (nr_tpl_coord_m g) (List.finRange r))
    closed := ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed t tc g.guard).mpr g.closed,
      nr_coord_all_closed_l (fun j => nr_tag_coord_m_freeClosed _ _ _ _ _
        rfl rfl (tc (g.tag j)) (tc (g.key j)) rfl) _⟩
    bounded := .conj (g.bounded.bind_l t) (nr_coord_all_delta_l (fun _ => nr_tag_coord_delta_l ..) _)
    queries := (List.finRange r).map (fun j => (j.castAdd n,(g.value j).natAdd r)) }

noncomputable def Nr_tpl.reject_d {n m r} (g : Nr_tpl n m r) (A k f : M.Domain) (a : Fin m → M.Domain) : Prop :=
  ∃ v : Fin n → M.Domain, (∀ i, M.mem (v i) A) ∧
    Formula.satisfies ⟨Fin.addCases v a,fun _ => A⟩ g.guard ∧
    ∀ j, Nr_tag_value_d A k f (Fin.addCases v a (g.tag j)) (Fin.addCases v a (g.key j)) (v (g.value j))

/-- 编译后的规则保留恰好同一组失败。新增坐标来自被读实数的实际定义域。 -/
theorem Nr_tpl.rule_l (ext : Extensional M) {n m r} (g : Nr_tpl n m r)
    {ω A k f : M.Domain} (ωA : M.MemberSubset ω A) (ff : Fn0_d ω ω f)
    (a : Fin m → M.Domain) :
    (g.rule_m A k a).reject_d f ↔ g.reject_d A k f a := by
  let a' : Fin (m+2) → M.Domain := Fin.cases A (Fin.cases k a)
  let t := nr_tpl_slot_m n m r
  have guard (w : Fin (r+n) → M.Domain) :
      let v : Fin n → M.Domain := fun i => w (i.natAdd r)
      let e : Fin (n+m) → M.Domain := Fin.addCases v a
      let η : Env M ((r+n)+(m+2)) := ⟨Fin.addCases w a',fun _ => A⟩
      Formula.satisfies η (g.rule_m A k a).guard ↔
        Formula.satisfies ⟨e,fun _ => A⟩ g.guard ∧
          ∀ j, Nr_tag_coord_d A k (e (g.tag j)) (e (g.key j)) (w (j.castAdd n)) := by
    dsimp only
    let η : Env M ((r+n)+(m+2)) := ⟨Fin.addCases w a',fun _ => A⟩
    let v : Fin n → M.Domain := fun i => w (i.natAdd r)
    let e : Fin (n+m) → M.Domain := Fin.addCases v a
    have slots : (fun j => (t j).eval η) = e := by
      funext j
      refine Fin.addCases (motive := fun j => (t j).eval η = e j) ?_ ?_ j
      · intro i
        simp only [t,nr_tpl_slot_m,e,η,Definitional.Term.eval,Fin.addCases_left]
        rfl
      · intro i
        simp only [t,nr_tpl_slot_m,e,η,Definitional.Term.eval,Fin.addCases_right]
        rfl
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · exact (Formula.satisfies_bind_closed_l ⟨g.guard,g.closed⟩ η (.bound ((0 : Fin (m+2)).natAdd (r+n))) t).trans
        (Formula.closed_env_l g.guard g.closed slots)
    · refine (nr_coord_all_sat_l η (nr_tpl_coord_m g) (List.finRange r)).trans ?_
      have read j := nr_tag_coord_sat_l ext η
        (.bound ((0 : Fin (m+2)).natAdd (r+n))) (.bound ((1 : Fin (m+2)).natAdd (r+n)))
        (t (g.tag j)) (t (g.key j)) (.bound ((j.castAdd n).castAdd (m+2)))
      have checked j : Formula.satisfies η (nr_tpl_coord_m g j) ↔
          Nr_tag_coord_d A k (e (g.tag j)) (e (g.key j)) (w (j.castAdd n)) := by
        simpa only [nr_tpl_coord_m,Term.eval_bound,η,Fin.addCases_right,Fin.addCases_left,
          congrFun slots] using! read j
      exact ⟨fun h j => (checked j).mp (h j (List.mem_finRange j)),
        fun h j _ => (checked j).mpr (h j)⟩
  constructor
  · rintro ⟨w,ww,h,reads⟩
    have h := (guard w).mp h
    refine ⟨fun i => w (i.natAdd r),fun i => ww (i.natAdd r),h.1,fun j => ?_⟩
    exact ⟨w (j.castAdd n),h.2 j,reads _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)⟩
  · rintro ⟨v,vA,h,reads⟩
    obtain_dep ⟨idx,hi⟩ := Classical.axiomOfChoice reads
    let w : Fin (r+n) → M.Domain := Fin.addCases idx v
    have legal : ∀ i, M.mem (w i) A := by
      refine fun i => Fin.addCases (motive := fun j => M.mem (w j) A) ?_ ?_ i
      · intro j
        simpa only [w,Fin.addCases_left] using ωA (idx j) (ff.bound_l (hi j).2).1
      · intro j
        simpa only [w,Fin.addCases_right] using vA j
    have hv : (fun i => w (i.natAdd r)) = v := funext fun i => Fin.addCases_right i
    refine ⟨w,legal,(guard w).mpr ?_,?_⟩
    · rw [hv]
      refine ⟨h,fun j => ?_⟩
      have eq : w (j.castAdd n) = idx j := Fin.addCases_left j
      exact eq.symm ▸ (hi j).1
    · intro p hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      simpa only [w,Fin.addCases_left,Fin.addCases_right] using (hi j).2

end YesMetaZFC.SetTheory.Internal
end _merged_0_NumericTaggedRule

section _merged_1_NumericGateRule
/-! # 原子与联结词共用的真值标签规则 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

inductive Nr_gate where
  | bot | top | copy | neg | bin (b : Nr_op)

noncomputable def Nr_gate.denote : Nr_gate → Prop → Prop → Prop
  | .bot, _, _ => False
  | .top, _, _ => True
  | .copy, p, _ => p
  | .neg, p, _ => ¬ p
  | .bin b, p, q => b.denote p q

private noncomputable def Nr_gate.form_m {d} (g : Nr_gate) (p q : Formula 1 d) : Formula 1 d :=
  match g with
  | .bot => .falsum
  | .top => .truth
  | .copy => p
  | .neg => .neg p
  | .bin b => b.form_m p q

private theorem Nr_gate.form_closed_l {d} (g : Nr_gate) {p q : Formula 1 d}
    (hp : p.FreeClosed) (hq : q.FreeClosed) : (g.form_m p q).FreeClosed := by
  cases g with
  | bot | top => trivial
  | copy | neg => exact hp
  | bin b => exact b.form_closed_l hp hq

private theorem Nr_gate.form_delta_l {d} (g : Nr_gate) {p q : Formula 1 d}
    (hp : p.IsDelta0) (hq : q.IsDelta0) : (g.form_m p q).IsDelta0 := by
  cases g with
  | bot => exact .falsum
  | top => exact .truth
  | copy => exact hp
  | neg => exact .neg hp
  | bin b => exact b.form_delta_l hp hq

private theorem Nr_gate.form_sat_l {d} (g : Nr_gate) (ρ : Env M d) (p q : Formula 1 d) :
    Formula.satisfies ρ (g.form_m p q) ↔ g.denote (Formula.satisfies ρ p) (Formula.satisfies ρ q) := by
  cases g with
  | bot => exact Formula.satisfies_falsum_iff ..
  | top => exact Formula.satisfies_truth_iff ..
  | copy => exact Iff.rfl
  | neg => exact Formula.satisfies_neg_iff ..
  | bin b => exact b.form_sat_l ρ p q

private noncomputable def nr_gate_slots_m (m : Nat) : Fin (3+m) → Term (6+(4+m)) :=
  Fin.addCases (fun i => .bound ⟨i.val,by omega⟩) (fun i => .bound ⟨10+i.val,by omega⟩)

/-- 守卫确定三行，三次查读确定它们的真值。原子可以使用不同的输入行。 -/
noncomputable def nr_gate_tpl_m {m} (g : Nr_gate) (φ : Formula 1 (3+m)) (hc : φ.FreeClosed) (hd : φ.IsDelta0) :
    Nr_tpl 6 (4+m) 3 :=
  let t := nr_gate_slots_m m
  have clean i : (t i).freeSupport = [] := by
    refine Fin.addCases (motive := fun j => (t j).freeSupport = []) ?_ ?_ i
    · intro j
      simp only [t,nr_gate_slots_m,Fin.addCases_left]
      rfl
    · intro j
      simp only [t,nr_gate_slots_m,Fin.addCases_right]
      rfl
  let o : Term (6+(4+m)) := .bound ⟨9,by omega⟩
  let v (i : Fin 3) : Term (6+(4+m)) := .bound ⟨3+i.val,by omega⟩
  let b i := Formula.extensionalEq (v i) o
  have bc i : (b i).FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  { guard := .conj (φ.bind t) (.neg (.iff (b 0) (g.form_m (b 1) (b 2))))
    closed := ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed t clean φ).mpr hc,
      ⟨bc 0,g.form_closed_l (bc 1) (bc 2)⟩⟩
    bounded := .conj (hd.bind_l t) (.neg (.iff (.atom ..) (g.form_delta_l (.atom ..) (.atom ..))))
    tag := fun i => ⟨6+i.val,by omega⟩
    key := fun i => ⟨i.val,by omega⟩
    value := fun i => ⟨3+i.val,by omega⟩ }

noncomputable def nr_gate_rule_m {m} (A k one : M.Domain) (tags : Fin 3 → M.Domain) (a : Fin m → M.Domain)
    (g : Nr_gate) (φ : Formula 1 (3+m)) (hc : φ.FreeClosed) (hd : φ.IsDelta0) : Af_rule M :=
  (nr_gate_tpl_m g φ hc hd).rule_m A k
    (@Fin.addCases 4 m (fun _ => M.Domain) (@Fin.lastCases 3 (fun _ => M.Domain) one tags) a)

noncomputable abbrev Nr_gate_task_d {m} (A : M.Domain) (a : Fin m → M.Domain) (φ : Formula 1 (3+m))
    (u : Fin 3 → M.Domain) : Prop :=
  (∀ i, M.mem (u i) A) ∧ Formula.satisfies ⟨Fin.addCases u a,fun _ => A⟩ φ

/-- 实际查读同一行总是得到同一真值。有限查读规则恰好检验守卫指定的真值等式。 -/
theorem nr_gate_rule_l (ext : Extensional M) (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω A E S k f one : M.Domain} (ew : M.MemberSubset E ω) (ref : Wc_iso_d E S A k)
    (ωA : M.MemberSubset ω A) (ff : Fn0_d ω ω f) {m}
    (tags : Fin 3 → M.Domain) (a : Fin m → M.Domain) (g : Nr_gate)
    (φ : Formula 1 (3+m)) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (keys : ∀ u, Nr_gate_task_d A a φ u →
      ∀ i p, KPair_d M p (tags i) (u i) → M.mem p A) :
    ¬ (nr_gate_rule_m A k one tags a g φ hc hd).reject_d f ↔
      ∀ u, Nr_gate_task_d A a φ u →
        (Nr_tag_value_d A k f (tags 0) (u 0) one ↔
          g.denote (Nr_tag_value_d A k f (tags 1) (u 1) one) (Nr_tag_value_d A k f (tags 2) (u 2) one)) := by
  classical
  let t := nr_gate_tpl_m g φ hc hd
  let a' : Fin (4+m) → M.Domain :=
    @Fin.addCases 4 m (fun _ => M.Domain) (@Fin.lastCases 3 (fun _ => M.Domain) one tags) a
  have unpack : t.reject_d A k f a' ↔
      ∃ u v : Fin 3 → M.Domain, Nr_gate_task_d A a φ u ∧
        (∀ i, Nr_tag_value_d A k f (tags i) (u i) (v i)) ∧
        ¬ (v 0 = one ↔ g.denote (v 1 = one) (v 2 = one)) := by
    have guard (w : Fin 6 → M.Domain) :
        let u : Fin 3 → M.Domain := fun i => w (i.castAdd 3)
        let v : Fin 3 → M.Domain := fun i => w (i.natAdd 3)
        let ρ : Env M (6+(4+m)) := ⟨Fin.addCases w a',fun _ => A⟩
        Formula.satisfies ρ t.guard ↔ Formula.satisfies ⟨Fin.addCases u a,fun _ => A⟩ φ ∧
          ¬ (v 0 = one ↔ g.denote (v 1 = one) (v 2 = one)) := by
      dsimp only
      let ρ : Env M (6+(4+m)) := ⟨Fin.addCases w a',fun _ => A⟩
      have args : (fun j => ((nr_gate_slots_m m) j).eval ρ) =
          Fin.addCases (fun i : Fin 3 => w (i.castAdd 3)) a := by
        funext j
        refine Fin.addCases (motive := fun j => ((nr_gate_slots_m m) j).eval ρ =
            Fin.addCases (fun i : Fin 3 => w (i.castAdd 3)) a j) ?_ ?_ j
        · intro i
          have z : (⟨i.val,by omega⟩ : Fin (6+(4+m))) = (i.castAdd 3).castAdd (4+m) := Fin.ext rfl
          simp only [nr_gate_slots_m,Fin.addCases_left,Term.eval_bound,z,ρ]
        · intro i
          have z : (⟨10+i.val,by omega⟩ : Fin (6+(4+m))) = (i.natAdd 4).natAdd 6 := Fin.ext (by simp only [Fin.val_natAdd]; omega)
          simp only [nr_gate_slots_m,Fin.addCases_right,Term.eval_bound,z,ρ,a']
      refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
      · exact (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ ρ (.bound ⟨9,by omega⟩) (nr_gate_slots_m m)).trans
          (Formula.closed_env_l φ hc args)
      · simp only [Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,Nr_gate.form_sat_l,
          Formula.satisfies_extensionalEq_iff_eq ext]
        rfl
    have reads (w : Fin 6 → M.Domain) (i : Fin 3) :
        let e : Fin (6+(4+m)) → M.Domain := Fin.addCases w a'
        Nr_tag_value_d A k f (e (t.tag i)) (e (t.key i)) (w (t.value i)) ↔
          Nr_tag_value_d A k f (tags i) (w (i.castAdd 3)) (w (i.natAdd 3)) := by
      dsimp only
      have ht : t.tag i = (i.castSucc.castAdd m).natAdd 6 := Fin.ext rfl
      have hk : t.key i = (i.castAdd 3).castAdd (4+m) := Fin.ext rfl
      have hv : t.value i = i.natAdd 3 := Fin.ext rfl
      simp only [ht,hk,hv,Fin.addCases_right,Fin.addCases_left,a',Fin.lastCases_castSucc]
    constructor
    · rintro ⟨w,wA,h,hr⟩
      obtain_dep ⟨h,bad⟩ := (guard w).mp h
      exact ⟨_,_,⟨fun i => wA (i.castAdd 3),h⟩,fun i => (reads w i).mp (hr i),bad⟩
    · rintro ⟨u,v,⟨uA,h⟩,hr,bad⟩
      have vA i : M.mem (v i) A := by
        obtain_dep ⟨_,_,iv⟩ := hr i
        exact ωA (v i) (ff.bound_l iv).2
      let w : Fin 6 → M.Domain := @Fin.addCases 3 3 (fun _ => M.Domain) u v
      refine ⟨w,?_,(guard w).mpr ?_,fun i => (reads w i).mpr ?_⟩
      · intro i
        refine Fin.addCases (m := 3) (n := 3) (motive := fun j => M.mem (w j) A) ?_ ?_ i
        · intro j
          simpa only [w,Fin.addCases_left] using uA j
        · intro j
          simpa only [w,Fin.addCases_right] using vA j
      · simpa only [w,Fin.addCases_left,Fin.addCases_right] using! And.intro h bad
      · simpa only [w,Fin.addCases_left,Fin.addCases_right] using hr i
  refine not_congr ((t.rule_l ext ωA ff a').trans unpack) |>.trans ⟨?_,?_⟩
  · intro pass u hu
    have found i := nr_tag_value_exists_l pair ew ref ff (keys u hu i)
    obtain_dep ⟨v,hr⟩ := Classical.axiomOfChoice found
    have bit i : (v i = one) ↔ Nr_tag_value_d A k f (tags i) (u i) one :=
      ⟨fun h => h ▸ hr i,fun h => nr_tag_value_unique_l ext ref ff (hr i) h⟩
    have ok : v 0 = one ↔ g.denote (v 1 = one) (v 2 = one) :=
      Classical.byContradiction (fun bad => pass ⟨u,v,hu,hr,bad⟩)
    rw [bit 0,bit 1,bit 2] at ok
    exact ok
  · rintro pass ⟨u,v,hu,hr,bad⟩
    have bit i : (v i = one) ↔ Nr_tag_value_d A k f (tags i) (u i) one :=
      ⟨fun h => h ▸ hr i,fun h => nr_tag_value_unique_l ext ref ff (hr i) h⟩
    exact bad (by rw [bit 0,bit 1,bit 2]; exact pass u hu)

end YesMetaZFC.SetTheory.Internal
end _merged_1_NumericGateRule
