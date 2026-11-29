import YesMetaZFC.Model.SetTheory.Relations.NumericExistentialRule

/-! # 把带标签的有限读数编到同一张实数表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

/-- 守卫使用原任务的坐标与参数。每次查读指定标签、键及保存读值的坐标。 -/
structure Nr_tpl (n m r : Nat) where
  guard : Formula 1 (n+m)
  closed : guard.FreeClosed
  bounded : guard.IsDelta0
  tag : Fin r → Fin (n+m)
  key : Fin r → Fin (n+m)
  value : Fin r → Fin n

private def nr_coord_all_m {r d} (φ : Fin r → Formula 1 d) : List (Fin r) → Formula 1 d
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

private def nr_tpl_slot_m (n m r : Nat) : Fin (n+m) → Term ((r+n)+(m+2)) :=
  Fin.addCases (fun i => .bound ((i.natAdd r).castAdd (m+2)))
    (fun i => .bound ((i.succ.succ).natAdd (r+n)))

private def nr_tpl_coord_m {n m r} (g : Nr_tpl n m r) (j : Fin r) : Formula 1 ((r+n)+(m+2)) :=
  let t := nr_tpl_slot_m n m r
  nr_tag_coord_m (.bound ((0 : Fin (m+2)).natAdd (r+n))) (.bound ((1 : Fin (m+2)).natAdd (r+n)))
    (t (g.tag j)) (t (g.key j)) (.bound ((j.castAdd n).castAdd (m+2)))

/-- 为每次带标签读取添加一个数字坐标见证，并保留原守卫。 -/
def Nr_tpl.rule_m {n m r} (g : Nr_tpl n m r) (A k : M.Domain) (a : Fin m → M.Domain) : Af_rule M :=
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

def Nr_tpl.reject_d {n m r} (g : Nr_tpl n m r) (A k f : M.Domain) (a : Fin m → M.Domain) : Prop :=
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
    obtain ⟨idx,hi⟩ := Classical.axiomOfChoice reads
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
