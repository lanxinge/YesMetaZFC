import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelGraph

/-! # 正次数移位的有限列代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j g i x A h F v w η m B G K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

/-- 只把同一个输入送进若干代表。合取中保留最后要检验的关系。 -/
theoremₛ Rj_def_d.finite_l {F G : Fin m → (Fin l → M.Domain) → Prop}
    (entry : ∀ i, Rj_def_d sx sy j g h (F i) (G i)) (test : Rj_def_d sx sy j g h Φ Ψ) :
    Rj_def_d sx sy j g h (l := l) (fun v => (∀ i, F i v) ∧ Φ v) (fun v => (∀ i, G i v) ∧ Ψ v) := by
  induction m with
  | zero =>
    refine test.congr_l (fun v _ => ?_) (fun v _ => ?_)
    all_goals exact ⟨fun h => ⟨fun i => i.elim0,h⟩,And.right⟩
  | succ m ih =>
    have rest := ih (F := fun i => F i.succ) (G := fun i => G i.succ) (fun i => entry _)
    refine ((entry 0).and_l Z lang rest).congr_l (fun v _ => ?_) (fun v _ => ?_)
    all_goals
      exact ⟨fun h => ⟨Fin.cases h.1 h.2.1,h.2.2⟩,fun h => ⟨h.1 0,(fun i => h.1 i.succ),h.2⟩⟩

omit lang in
theoremₛ Rj_def_d.block_l {F G : (Fin (l+m) → M.Domain) → Prop} (test : Rj_def_d sx sy j g h F G) :
    Rj_def_d sx sy j g h (l := l)
      (fun v => ∃ w : Fin m → M.Domain, (∀ i, M.mem (w i) X) ∧ F (rt_push_d (⟨v,fun _ => X⟩ : Env M l) m w).bound)
      (fun v => ∃ w : Fin m → M.Domain, (∀ i, M.mem (w i) Y) ∧ G (rt_push_d (⟨v,fun _ => Y⟩ : Env M l) m w).bound) := by
  induction m with
  | zero =>
    refine test.congr_l (fun v _ => ?_) (fun v _ => ?_)
    all_goals exact ⟨fun h => ⟨Fin.elim0,fun i => i.elim0,h⟩,fun ⟨_,_,h⟩ => h⟩
  | succ m ih =>
    have push (η : Env M (l+m)) (x : M.Domain) : (η.push x).bound = Fin.cases x η.bound :=
      funext (Fin.cases rfl fun _ => rfl)
    refine (ih test.ex_l).congr_l (fun v _ => ?_) (fun v _ => ?_)
    all_goals
      constructor
      · rintro ⟨w,wx,x,xx,ok⟩
        refine ⟨Fin.cases x w,Fin.cases xx wx,?_⟩
        simp only [rt_push_d,Fin.cases_zero,Fin.cases_succ,push]
        exact ok
      · rintro ⟨w,wx,ok⟩
        refine ⟨fun i => w i.succ,fun i => wx _,w 0,wx _,?_⟩
        simp only [rt_push_d,push] at ok
        exact ok

def Rj_values_d (X : M.Domain) (F : Fin l → M.Domain → M.Domain → Prop)
    (Φ : (Fin l → M.Domain) → Prop) (x : M.Domain) : Prop :=
  ∃ v : Fin l → M.Domain, (∀ i, M.mem (v i) X) ∧ (∀ i, F i x (v i)) ∧ Φ v

/-- 有限列同时代入。不同函数可分别用自己的程序和低级理论。 -/
theoremₛ Rj_def_d.values_l {F G : Fin l → M.Domain → M.Domain → Prop}
    (test : Rj_def_d sx sy j g h Φ Ψ)
    (entry : ∀ i, Rj_def_d sx sy j g h (l := 2) (fun v => F i (v 0) (v 1)) (fun v => G i (v 0) (v 1))) :
    Rj_def_d sx sy j g h (l := 1) (fun v => Rj_values_d X F Φ (v 0)) (fun v => Rj_values_d Y G Ψ (v 0)) := by
  let arg : Fin l → Fin (1+l) := fun i => ⟨i.val,by omega⟩
  let col (i : Fin l) : Fin 2 → Fin (1+l) := Fin.cases ⟨l,by omega⟩ (fun _ => arg i)
  have both := (test.rename_l arg).finite_l Z lang (fun i => (entry i).rename_l (col i))
  refine (both.block_l Z (l := 1) (m := l)).congr_l (fun v _ => ?_) (fun v _ => ?_)
  all_goals
    refine exists_congr fun w => and_congr_right fun _ => ?_
    refine and_congr (forall_congr' fun i => ?_) (iff_of_eq (congrArg _ (funext fun i => rt_push_new_l _ w i)))
    exact iff_of_eq (congr (congrArg _ (rt_push_old_l _ w (0 : Fin 1))) (rt_push_new_l _ w i))

end YesMetaZFC.SetTheory.InnerModel
