import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph

/-! # 有限列同级可定义图的同时代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c X B R : M.Domain}

/-- 有限参数的可定义关系类。一级存在式和实际的单表查询都满足这四条闭包。
不要求否定或全称量化保持次数。 -/
structure Rdf_closed_d (X : M.Domain)
    (C : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop) : Prop where
  congr : ∀ {n} {Φ Ψ : (Fin n → M.Domain) → Prop}, C Φ →
    (∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Ψ v)) → C Ψ
  rename : ∀ {m n} {Φ : (Fin n → M.Domain) → Prop}, C Φ → ∀ f : Fin n → Fin m,
    C (fun v => Φ (fun i => v (f i)))
  conj : ∀ {n} {Φ Ψ : (Fin n → M.Domain) → Prop}, C Φ → C Ψ → C (fun v => Φ v ∧ Ψ v)
  ex : ∀ {n} {Φ : (Fin (n+1) → M.Domain) → Prop}, C Φ →
    C (n := n) (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))

theoremₛ rs_closed_l {I : kpair_convention_l.Interpretation M} (model : Spred_d I c X B R) :
    Rdf_closed_d X (fun {_} => Rs_def_d model) :=
  ⟨fun h => h.congr_l,fun h => h.reindex_l,fun h => h.and_l,fun h => h.exists_l⟩

variable {C : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_closed_d X C) {m n : Nat}
include rules

/-- 读入给定矩阵的同时检查所有函数图。零元情形只保留矩阵。 -/
theoremₛ Rdf_closed_d.finite_l {Φ : Fin m → (Fin n → M.Domain) → Prop}
    {Ψ : (Fin n → M.Domain) → Prop} (all : ∀ i, C (Φ i)) (test : C Ψ) :
    C (n := n) (fun v => (∀ i, Φ i v) ∧ Ψ v) := by
  induction m with
  | zero =>
    exact rules.congr test fun _ _ => ⟨fun h => ⟨fun i => i.elim0,h⟩,And.right⟩
  | succ m ih =>
    have rest := ih (Φ := fun i v => Φ i.succ v) (fun i => all i.succ)
    exact rules.congr (rules.conj (all 0) rest) fun _ _ =>
      ⟨fun h => ⟨Fin.cases h.1 h.2.1,h.2.2⟩,fun h => ⟨h.1 0,(fun i => h.1 i.succ),h.2⟩⟩

/-- 保留 m 个实参，把前 n 个槽同时绑定为见证。 -/
theoremₛ Rdf_closed_d.block_l {Φ : (Fin (m+n) → M.Domain) → Prop} (test : C Φ) :
    C (n := m) (fun v => ∃ w : Fin n → M.Domain,
      (∀ i, M.mem (w i) X) ∧ Φ (rt_push_d (⟨v,fun _ => X⟩ : Env M m) n w).bound) := by
  induction n with
  | zero =>
    exact rules.congr test fun _ _ =>
      ⟨fun h => ⟨Fin.elim0,fun i => i.elim0,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ n ih =>
    have push (η : Env M (m+n)) (x : M.Domain) : (η.push x).bound = Fin.cases x η.bound :=
      funext (Fin.cases rfl fun _ => rfl)
    refine rules.congr (ih (rules.ex test)) fun v _ => ?_
    constructor
    · rintro ⟨w,wx,x,xx,ok⟩
      refine ⟨Fin.cases x w,?_,?_⟩
      · intro j
        refine Fin.cases xx (fun i => ?_) j
        simpa only [Fin.cases_succ] using wx i
      · simp only [rt_push_d,Fin.cases_zero,Fin.cases_succ,push]
        exact ok
    · rintro ⟨w,wx,ok⟩
      refine ⟨fun i => w i.succ,fun i => wx _,w 0,wx _,?_⟩
      simp only [rt_push_d,push] at ok
      exact ok

/-- 固定一列图和共同输入的位置，检查各个槽的值。 -/
private theoremₛ Rdf_closed_d.graphs_l {f : Fin n → M.Domain}
    {Φ : (Fin (m+n) → M.Domain) → Prop}
    (entry : ∀ i, C (n := 2) (fun v => Rd_entry_d (v 0) (v 1) (f i)))
    (j : Fin m) (test : C Φ) :
    C (n := m+n) (fun v =>
      (∀ i, Rd_entry_d (v ⟨n+j.val,by omega⟩) (v ⟨i.val,by omega⟩) (f i)) ∧ Φ v) := by
  refine rules.finite_l (m := n) ?_ test
  intro i
  exact rules.rename (entry i) (Fin.cases (⟨n+j.val,by omega⟩ : Fin (m+n))
    (fun _ => ⟨i.val,by omega⟩))

/-- 对同一个输入求所有函数的值，再代入任意同级关系。 -/
theoremₛ Rdf_closed_d.values_l {Φ : (Fin n → M.Domain) → Prop} {f : Fin n → M.Domain}
    (test : C Φ)
    (entry : ∀ i, C (n := 2) (fun v => Rd_entry_d (v 0) (v 1) (f i))) :
    C (n := 1) (fun v => ∃ w : Fin n → M.Domain,
      (∀ i, M.mem (w i) X) ∧ (∀ i, Rd_entry_d (v 0) (w i) (f i)) ∧ Φ w) := by
  let arg : Fin n → Fin (1+n) := fun i => ⟨i.val,by omega⟩
  have both := rules.graphs_l entry (0 : Fin 1) (rules.rename test arg)
  refine rules.congr (rules.block_l both) fun v _ => ?_
  exact exists_congr fun w => and_congr_right fun _ => by
    simp only [arg,rt_push_old_l,rt_push_new_l]

/-- 保留待选值 y 和输入 s 两个实参。其余函数值全部在公式内量化。 -/
theoremₛ Rdf_closed_d.witness_l {Φ : (Fin (n+1) → M.Domain) → Prop} {f : Fin n → M.Domain}
    (test : C Φ)
    (entry : ∀ i, C (n := 2) (fun v => Rd_entry_d (v 0) (v 1) (f i))) :
    C (n := 2) (fun v => ∃ w : Fin n → M.Domain,
      (∀ i, M.mem (w i) X) ∧ (∀ i, Rd_entry_d (v 1) (w i) (f i)) ∧ Φ (Fin.cases (v 0) w)) := by
  let arg : Fin (n+1) → Fin (2+n) := Fin.cases ⟨n,by omega⟩ fun i => ⟨i.val,by omega⟩
  have both := rules.graphs_l entry (1 : Fin 2) (rules.rename test arg)
  refine rules.congr (rules.block_l both) fun v _ => ?_
  refine exists_congr fun w => and_congr_right fun _ => and_congr ?_ ?_
  · simp only [rt_push_old_l,rt_push_new_l]
  · apply iff_of_eq
    apply congrArg Φ
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact rt_push_old_l _ w (0 : Fin 2)
    · exact rt_push_new_l _ w j

end YesMetaZFC.SetTheory.InnerModel
