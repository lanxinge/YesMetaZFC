import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelFormula

/-! # 共同公式的参数取像
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f i x y a b A n t h F q p v η m : M.Domain}
variable {B G N l : M.Domain}

variable {Jp : kpair_convention_l.Interpretation M} (sx : Spred_d Jp c X A R) (sy : Spred_d Jp e Y B S)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}

/-- 两边使用同一个程序，集合参数恰为图 j 下的一对。任意多个参数可以合为一对。 -/
def Rj_open_d (j : M.Domain) (Φ Ψ : (Fin l → M.Domain) → Prop) : Prop :=
  ∃ p q, Rd_entry_d p q j ∧ ∃ F G : (Fin (l+1) → M.Domain) → Prop, Rj_form_d sx sy F G ∧
    (∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ F (Fin.cases p v))) ∧
    (∀ v, (∀ i, M.mem (v i) Y) → (Ψ v ↔ G (Fin.cases q v)))

variable {sx sy}

theoremₛ Rj_form_d.bind_l {F G : (Fin (l+1) → M.Domain) → Prop}
    (h : Rj_form_d sx sy F G) (pq : Rd_entry_d p q j) :
    Rj_open_d sx sy j (l := l) (fun v => F (Fin.cases p v)) (fun v => G (Fin.cases q v)) :=
  ⟨p,q,pq,F,G,h,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theoremₛ Rj_open_d.congr_l (h : Rj_open_d sx sy j Φ Ψ)
    (left : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Φ' v))
    (right : ∀ v, (∀ i, M.mem (v i) Y) → (Ψ v ↔ Ψ' v)) : Rj_open_d sx sy j Φ' Ψ' := by
  haveₛ⟨p,q,pq,F,G,form,src,dst⟩ := h
  exact ⟨p,q,pq,F,G,form,fun v a => (left v a).symm.trans (src v a),
    fun v a => (right v a).symm.trans (dst v a)⟩

theoremₛ Rj_open_d.rename_l (h : Rj_open_d sx sy j Φ Ψ) (f : Fin l → Fin m) :
    Rj_open_d sx sy j (fun v => Φ (fun i => v (f i))) (fun v => Ψ (fun i => v (f i))) := by
  haveₛ⟨p,q,pq,F,G,form,src,dst⟩ := h
  let b : Fin (l+1) → Fin (m+1) := Fin.cases 0 (fun i => (f i).succ)
  have eq (x : M.Domain) (v : Fin m → M.Domain) :
      (fun i => Fin.cases x v (b i)) = Fin.cases x (fun i => v (f i)) :=
    funext (Fin.cases rfl fun _ => rfl)
  refine ⟨p,q,pq,_,_,form.rename_l b,fun v a => ?_,fun v a => ?_⟩
  · rw [eq]
    exact src _ fun i => a (f i)
  · rw [eq]
    exact dst _ fun i => a (f i)

theoremₛ Rj_open_d.ex_l {Φ Ψ : (Fin (l+1) → M.Domain) → Prop} (h : Rj_open_d sx sy j Φ Ψ) :
    Rj_open_d sx sy j (l := l) (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))
      (fun v => ∃ x, M.mem x Y ∧ Ψ (Fin.cases x v)) := by
  haveₛ⟨p,q,pq,F,G,form,src,dst⟩ := h
  let b : Fin (l+2) → Fin (l+2) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
  have eq (x y : M.Domain) (v : Fin l → M.Domain) :
      (fun i => Fin.cases x (Fin.cases y v) (b i)) = Fin.cases y (Fin.cases x v) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  refine ⟨p,q,pq,_,_,(form.rename_l b).ex_l,fun v a => ?_,fun v a => ?_⟩
  · refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [eq]
    exact src _ (Fin.cases hx a)
  · refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [eq]
    exact dst _ (Fin.cases hx a)

/-- 将参数槽从公式的首位搬到环境中，保留所有自由实参。 -/
theoremₛ Rp_form_d.bind_l {F : (Fin (l+1) → M.Domain) → Prop}
    (h : Rp_form_d sx F) (px : M.mem p X) : Rs_def_d sx (n := l) (fun v => F (Fin.cases p v)) := by
  haveₛ⟨φ,pr,hc,read⟩ := h
  let N := smdl_structure_l Jp (R := R) sx.1.2.1
  let η : Env N 1 := ⟨fun _ => ⟨p,px⟩,fun _ => ⟨p,px⟩⟩
  let f : Fin (l+1) → Fin (1+l) := Fin.cases ⟨l,by omega⟩ fun i => ⟨i.val,by omega⟩
  refine ⟨1,η,φ.rename f,pr.bind_l (fun i => .bound (f i)),
    (Definitional.Formula.freeClosed_rename f φ).mpr hc,fun v => ?_⟩
  rw [Formula.satisfies_rename,read]
  refine iff_of_eq (congrArg F (funext (Fin.cases ?_ fun i => ?_)))
  · exact congrArg Subtype.val (rt_push_old_l η v 0)
  · exact congrArg Subtype.val (rt_push_new_l η v i)

variable {k : M.Models KP} {srcM : Spred_d (kp_pair_l k) c X A R} {dstM : Spred_d (kp_pair_l k) e Y B S}

theoremₛ Rj_form_d.open_l (fn : M.IsSetFunctionFromTo (kp_pair_l k) j X Y)
    (form : Rj_form_d srcM dstM Φ Ψ) : Rj_open_d srcM dstM j Φ Ψ := by
  haveₛ⟨p,px⟩ := srcM.1.2.1
  chaseₛ [fn] at p as ⟨q,_,pq⟩
  exact ⟨p,q,pq,_,_,form.rename_l Fin.succ,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theoremₛ Rj_open_d.def_l (fn : M.IsSetFunctionFromTo (kp_pair_l k) j X Y) (h : Rj_open_d srcM dstM j Φ Ψ) :
    Rs_def_d srcM Φ ∧ Rs_def_d dstM Ψ := by
  haveₛ⟨p,q,pq,F,G,⟨φ,pr,hc,left,right⟩,src,dst⟩ := h
  have a : Rp_form_d srcM F := ⟨φ,pr,hc,left⟩
  have b : Rp_form_d dstM G := ⟨φ,pr,hc,right⟩
  exact ⟨(a.bind_l (fn.input_mem_of_pairMember pq)).congr_l fun v t => (src v t).symm,
    (b.bind_l (fn.output_mem_of_pairMember pq)).congr_l fun v t => (dst v t).symm⟩

end YesMetaZFC.SetTheory.InnerModel
