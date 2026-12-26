import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelPair
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterJointInput
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeKinds

/-! # 在两个模型中解释同一正次数定义
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f i x y a b A h F v w m B G : M.Domain}
variable {l : M.Domain}

variable {Jp : kpair_convention_l.Interpretation M} (sx : Spred_d Jp c X A R) (sy : Spred_d Jp e Y B S)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}

/-- 存在一个真实的低级输入使矩阵成立。一级只多放一个无关实参。 -/
def Rj_val_d (X : M.Domain) (g : Ru_kind M) (Φ : (Fin l → M.Domain) → Prop)
    (F : (Fin (l+1) → M.Domain) → Prop) : Prop :=
  ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ ∃ w, Rj_arg_d X g w ∧ F (Fin.cases w v))

/-- 在两个实际次数上用相同矩阵和互为像的参数定义关系。
不限制表见证落在图的值域中。 -/
def Rj_def_d (j : M.Domain) (g h : Ru_kind M) (Φ Ψ : (Fin l → M.Domain) → Prop) : Prop :=
  ∃ F G : (Fin (l+1) → M.Domain) → Prop, Rj_open_d sx sy j F G ∧
    Rj_val_d X g Φ F ∧ Rj_val_d Y h Ψ G

variable {sx sy} {g h : Ru_kind M}

theoremₛ Rj_def_d.congr_l (test : Rj_def_d sx sy j g h Φ Ψ)
    (left : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Φ' v))
    (right : ∀ v, (∀ i, M.mem (v i) Y) → (Ψ v ↔ Ψ' v)) : Rj_def_d sx sy j g h Φ' Ψ' := by
  haveₛ⟨F,G,form,src,dst⟩ := test
  exact ⟨F,G,form,fun v a => (left v a).symm.trans (src v a),
    fun v a => (right v a).symm.trans (dst v a)⟩

theoremₛ Rj_def_d.rename_l (test : Rj_def_d sx sy j g h Φ Ψ) (f : Fin l → Fin m) :
    Rj_def_d sx sy j g h (fun v => Φ (fun i => v (f i))) (fun v => Ψ (fun i => v (f i))) := by
  haveₛ⟨F,G,form,src,dst⟩ := test
  let b : Fin (l+1) → Fin (m+1) := Fin.cases 0 (fun i => (f i).succ)
  have eq (x : M.Domain) (v : Fin m → M.Domain) :
      (fun i => Fin.cases x v (b i)) = Fin.cases x (fun i => v (f i)) :=
    funext (Fin.cases rfl fun _ => rfl)
  refine ⟨_,_,form.rename_l b,fun v a => ?_,fun v a => ?_⟩
  · simp only [eq]
    exact src _ fun i => a (f i)
  · simp only [eq]
    exact dst _ fun i => a (f i)

private theoremₛ rj_push_l {Φ : (Fin (l+1) → M.Domain) → Prop}
    {F : (Fin (l+2) → M.Domain) → Prop} (src : Rj_val_d X g Φ F) :
    Rj_val_d X g (l := l) (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))
      (fun v => ∃ x, M.mem x X ∧ F (Fin.cases (v 0) (Fin.cases x (fun i => v i.succ)))) := by
  intro v a
  constructor
  · rintro ⟨x,xx,ok⟩
    haveₛ⟨w,iw,hit⟩ := (src _ (Fin.cases xx a)).mp ok
    exact ⟨w,iw,x,xx,hit⟩
  rintro ⟨w,iw,x,xx,hit⟩
  exact ⟨x,xx,(src _ (Fin.cases xx a)).mpr ⟨w,iw,hit⟩⟩

theoremₛ Rj_def_d.ex_l {Φ Ψ : (Fin (l+1) → M.Domain) → Prop} (test : Rj_def_d sx sy j g h Φ Ψ) :
    Rj_def_d sx sy j g h (l := l) (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))
      (fun v => ∃ x, M.mem x Y ∧ Ψ (Fin.cases x v)) := by
  haveₛ⟨F,G,form,src,dst⟩ := test
  let b : Fin (l+2) → Fin (l+2) := Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
  have eq (x : M.Domain) (v : Fin (l+1) → M.Domain) :
      (fun i => Fin.cases x v (b i)) = Fin.cases (v 0) (Fin.cases x (fun i => v i.succ)) :=
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
  refine ⟨_,_,(form.rename_l b).ex_l,?_,?_⟩
  · simp only [eq]
    exact rj_push_l src
  · simp only [eq]
    exact rj_push_l dst

theoremₛ Rj_open_d.raise_l (ix : ∃ w, Rj_arg_d X g w) (iy : ∃ w, Rj_arg_d Y h w)
    (form : Rj_open_d sx sy j Φ Ψ) : Rj_def_d sx sy j g h Φ Ψ := by
  haveₛ⟨x,hx⟩ := ix
  haveₛ⟨y,hy⟩ := iy
  exact ⟨_,_,form.rename_l Fin.succ,fun _ _ =>
    ⟨fun h => ⟨x,hx,h⟩,fun ⟨_,_,h⟩ => h⟩,fun _ _ => ⟨fun h => ⟨y,hy,h⟩,fun ⟨_,_,h⟩ => h⟩⟩

theoremₛ Rj_val_d.def_l {F : (Fin (l+1) → M.Domain) → Prop}
    (test : Rj_val_d X g Φ F) (form : Rs_def_d sx F) : Ru_def_d sx g Φ := by
  cases g with
  | one => exact form.exists_l.congr_l fun v a => (test v a).symm
  | step _ _ _ _ => exact ⟨F,form,test⟩

theoremₛ Rj_def_d.def_l {k : M.Models KP}
    {sx : Spred_d (kp_pair_l k) c X A R} {sy : Spred_d (kp_pair_l k) e Y B S} (fn : M.IsSetFunctionFromTo (kp_pair_l k) j X Y)
    (test : Rj_def_d sx sy j g h Φ Ψ) : Ru_def_d sx g Φ ∧ Ru_def_d sy h Ψ := by
  haveₛ⟨F,G,form,src,dst⟩ := test
  haveₛ⟨a,b⟩ := form.def_l fn
  exact ⟨src.def_l a,dst.def_l b⟩

end YesMetaZFC.SetTheory.InnerModel
