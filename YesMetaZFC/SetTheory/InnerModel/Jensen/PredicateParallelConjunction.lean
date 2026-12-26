import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelLanguage

/-! # 正次数定义的同步合取
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f i x y a b r A V h F v w η m : M.Domain}
variable {B U G K l : M.Domain}

variable {l : Nat} {g : Ru_kind M} {Φ Ψ : (Fin l → M.Domain) → Prop}

private theoremₛ rj_merge_l {F G : (Fin (l+1) → M.Domain) → Prop}
    (mem : ∀ w, Rj_arg_d X g w → M.mem w X) (joint : Rj_joint_d X g i)
    (left : Rj_val_d X g Φ F) (right : Rj_val_d X g Ψ G) :
    Rj_val_d X g (l := l) (fun v => Φ v ∧ Ψ v)
      (fun v => ∃ y, M.mem y X ∧ ∃ x, M.mem x X ∧ Rj_split_d X g.uses_table i (v 0) x y ∧
        F (Fin.cases x (fun a => v a.succ)) ∧ G (Fin.cases y (fun a => v a.succ))) := by
  intro v a
  constructor
  · rintro ⟨h,k⟩
    haveₛ⟨x,ix,f⟩ := (left v a).mp h
    haveₛ⟨y,iy,r⟩ := (right v a).mp k
    have xx := mem _ ix
    have yx := mem _ iy
    haveₛ⟨w,iw,split⟩ := (joint x y xx yx).mpr ⟨ix,iy⟩
    exact ⟨w,iw,y,yx,x,xx,split,f,r⟩
  rintro ⟨w,iw,y,yx,x,xx,split,f,r⟩
  haveₛ⟨ix,iy⟩ := (joint x y xx yx).mp ⟨w,iw,split⟩
  exact ⟨(left v a).mpr ⟨x,ix,f⟩,(right v a).mpr ⟨y,iy,r⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}
include Z lang

/-- 两个公式只需在同级可定义。参数和用来作证的真理论均可不同。 -/
theoremₛ Rj_def_d.and_l (a : Rj_def_d sx sy j g h Φ Ψ) (b : Rj_def_d sx sy j g h Φ' Ψ') :
    Rj_def_d sx sy j g h (fun v => Φ v ∧ Φ' v) (fun v => Ψ v ∧ Ψ' v) := by
  haveₛ⟨F,G,first,src,dst⟩ := a
  haveₛ⟨U,V,second,left,right⟩ := b
  haveₛ⟨i,ii,ix,iy⟩ := lang.common
  have split : Rj_open_d sx sy j (l := 3)
      (fun v => Rj_split_d X g.uses_table i (v 0) (v 1) (v 2))
      (fun v => Rj_split_d Y h.uses_table i (v 0) (v 1) (v 2)) := by
    rw [← lang.same]
    exact (rj_split_l Z sx lang.tx sy lang.ty g.uses_table).bind_l ii
  let col (x : Fin (l+3)) : Fin (l+1) → Fin (l+3) := Fin.cases x (fun i => i.succ.succ.succ)
  have eq (x : Fin (l+3)) (v : Fin (l+3) → M.Domain) :
      (fun i => v (col x i)) = Fin.cases (v x) (fun i => v i.succ.succ.succ) :=
    funext (Fin.cases rfl fun _ => rfl)
  have tag := split.rename_l (fun i => ([2,0,1] : List (Fin (l+3))).get i)
  have both := (first.rename_l (col 0)).and_l Z lang.tx lang.ty lang.cx lang.map (second.rename_l (col 1))
  have pack := tag.and_l Z lang.tx lang.ty lang.cx lang.map both
  simp only [eq] at pack
  exact ⟨_,_,pack.ex_l.ex_l,rj_merge_l lang.mx ix src left,rj_merge_l lang.my iy dst right⟩

theoremₛ Rj_form_d.raise_l (form : Rj_form_d sx sy Φ Ψ) :
    Rj_def_d sx sy j g h Φ Ψ :=
  (form.open_l lang.map.inject.1).raise_l lang.ix lang.iy

theoremₛ Rj_lang_d.delta_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (φ : Formula 1 l) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (read : ∀ η : Env M l, Formula.satisfies η φ ↔ Φ η.bound) :
    Rj_def_d sx sy j g h Φ Φ :=
  (rj_delta_l Z sx sy lang.tx lang.ty φ hd hc read).raise_l Z lang

end YesMetaZFC.SetTheory.InnerModel
