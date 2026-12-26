import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelPair

/-! # 任意一级定义的参数代入与取像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j i x r A h F q p u v w η m B G N : M.Domain}
variable {ρ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j)
include Z
include tx ty cx map

/-- 代入互为像的一个参数。 -/
theoremₛ Rj_open_d.put_l {F G : (Fin (l+1) → M.Domain) → Prop}
    (form : Rj_open_d sx sy j F G) (pq : Rd_entry_d p q j) :
    Rj_open_d sx sy j (l := l) (fun v => F (Fin.cases p v)) (fun v => G (Fin.cases q v)) := by
  have eq : Rj_form_d sx sy (l := 2) (fun v => v 1 = v 0) (fun v => v 1 = v 0) :=
    rj_delta_l Z sx sy tx ty (set! (p x) ⟪x = p⟫)
      (.atom ..) (by closedₛ) (fun _ => Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
  have pin := (eq.bind_l pq).rename_l (fun _ => (0 : Fin (l+1)))
  refine (pin.and_l Z tx ty cx map form).ex_l.congr_l (fun v _ => ?_) (fun v _ => ?_)
  · change (∃ x, M.mem x X ∧ x = p ∧ F (Fin.cases x v)) ↔ _
    exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h,fun h => ⟨p,map.inject.1.input_mem_of_pairMember pq,rfl,h⟩⟩
  · change (∃ x, M.mem x Y ∧ x = q ∧ G (Fin.cases x v)) ↔ _
    exact ⟨fun ⟨_,_,e,h⟩ => e ▸ h,fun h => ⟨q,map.inject.1.output_mem_of_pairMember pq,rfl,h⟩⟩

/-- 依次代入有限列集合参数，保留 l 个可变实参。 -/
theoremₛ Rj_open_d.fill_l {F G : (Fin (l+m) → M.Domain) → Prop}
    (form : Rj_open_d sx sy j F G) {v : Fin m → M.Domain} (inside : ∀ i, M.mem (v i) X) :
    ∃ Ψ, Rj_open_d sx sy j (l := l)
      (fun w => F (rt_push_d (⟨w,fun _ => X⟩ : Env M l) m v).bound) Ψ := by
  induction m with
  | zero => exact ⟨_,form⟩
  | succ m ih =>
    haveₛ⟨q,_,pq⟩ := map.inject.1.2.2 _ (inside 0)
    haveₛ⟨Ψ,test⟩ := ih (form.put_l Z tx ty cx map pq) (v := fun i => v i.succ) (fun i => inside _)
    have push (η : Env M (l+m)) (p : M.Domain) :
        (η.push p).bound = Fin.cases p η.bound := funext (Fin.cases rfl fun _ => rfl)
    refine ⟨Ψ,test.congr_l (fun w _ => ?_) (fun _ _ => Iff.rfl)⟩
    simp only [rt_push_d,push]
    rfl

/-- 任一带参一级关系都能在目标语言中按原程序重新解释。
新关系由程序决定，无需源关系本身是模型的元素。 -/
theoremₛ Rs_def_d.image_l (sy : Spred_d I e Y B S) (test : Rs_def_d sx Φ) :
    ∃ Ψ, Rj_open_d sx sy j Φ Ψ := by
  haveₛ⟨r,ρ,φ,pr,hc,read⟩ := test
  have base : Rj_form_d sx sy (Rs_sat_d sx φ) (Rs_sat_d sy φ) :=
    ⟨φ,pr,hc,fun η => (rs_sat_iff_l sx hc η).symm,fun η => (rs_sat_iff_l sy hc η).symm⟩
  let col (i : Fin (r+l)) : Fin (l+r) :=
    if h : i.val < l then ⟨r+i.val,by omega⟩ else ⟨i.val-l,by omega⟩
  let p := fun i => (ρ.bound i).val
  haveₛ⟨Ψ,both⟩ := ((base.rename_l col).open_l map.inject.1).fill_l Z tx ty cx map
    (v := p) (fun i => (ρ.bound i).property)
  refine ⟨Ψ,both.congr_l (fun v inside => ?_) (fun _ _ => Iff.rfl)⟩
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let w : Fin l → N.Domain := fun i => ⟨v i,inside i⟩
  let η : Env M l := ⟨v,fun _ => X⟩
  have eq : (fun i => (rt_push_d η r p).bound (col i)) =
      (fun i => ((rt_push_d ρ l w).bound i).val) := by
    funext i
    unfold col
    split
    next h =>
      let u : Fin l := ⟨i.val,h⟩
      exact (rt_push_old_l η p u).trans (congrArg Subtype.val (rt_push_new_l ρ w u)).symm
    next h =>
      let u : Fin r := ⟨i.val-l,by omega⟩
      have id : (⟨l+u.val,by omega⟩ : Fin (r+l)) = i := Fin.ext (show l+(i.val-l) = i.val by omega)
      exact (rt_push_new_l η p u).trans (congrArg Subtype.val
        ((rt_push_old_l ρ w u).symm.trans (congrArg _ id)))
  exact (iff_of_eq (congrArg (Rs_sat_d sx φ) eq)).trans ((rs_sat_iff_l sx hc _).trans (read w))

end YesMetaZFC.SetTheory.InnerModel
