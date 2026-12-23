import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedProjection

/-! # 固定实参与普通参数环境
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i a b n h p v η χ B N : M.Domain}

variable {I : kpair_convention_l.Interpretation M} {hs : Spred_d I c X B R}
    {n : Nat} {Φ : (Fin n → M.Domain) → Prop} {g : Ru_kind M}
local_alias "N" => smdl_structure_l I (R := R) hs.1.2.1

/-- 从可定义的单点消去一个实参。 -/
theoremₛ Rdf_closed_d.fix_l {L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop}
    (rules : Rdf_closed_d X L) (ax : M.mem a X)
    (name : L (n := 1) (fun v => v 0 = a))
    {Ψ : (Fin (n+1) → M.Domain) → Prop} (form : L Ψ) :
    L (n := n) (fun v => Ψ (Fin.cases a v)) := by
  have tag := rules.rename name (fun _ => (0 : Fin (n+1)))
  refine rules.congr (rules.ex (rules.conj tag form)) fun v _ =>
    ⟨?_,fun h => ⟨a,ax,rfl,h⟩⟩
  rintro ⟨b,_,eq,h⟩
  change b = a at eq
  exact eq ▸ h

/-- 把有限自然数支持与 p 排在普通参数环境里。 -/
theoremₛ Rz_form_d.forget_l (px : M.mem p X) (form : Rz_form_d hs ω p Φ) :
    Rs_def_d hs Φ := by
  haveₛ⟨P,Px,_,_,χ,⟨φ,pr,hc,read⟩,eq⟩ := form
  let η : Env N 2 := ⟨fun i => [⟨P,Px⟩,⟨p,px⟩].get i,fun _ => ⟨p,px⟩⟩
  let arg : Fin (n+2) → Fin (2+n) :=
    Fin.cases ⟨n,by omega⟩ (Fin.cases ⟨n+1,by omega⟩ fun i => ⟨i.val,by omega⟩)
  refine ⟨2,η,φ.rename arg,pr.bind_l (fun i => .bound (arg i)),
    (Definitional.Formula.freeClosed_rename arg φ).mpr hc,fun v => ?_⟩
  rw [Formula.satisfies_rename]
  refine (read _).trans (Iff.trans (iff_of_eq (congrArg χ ?_))
    (eq _ fun i => (v i).property).symm)
  exact funext (Fin.cases (congrArg Subtype.val (rt_push_old_l η v 0))
    (Fin.cases (congrArg Subtype.val (rt_push_old_l η v 1))
      fun i => congrArg Subtype.val (rt_push_new_l η v i)))

theoremₛ Rz_def_d.forget_l (px : M.mem p X) (form : Rz_def_d hs ω p g Φ) :
    Ru_def_d hs g Φ := by
  cases g with
  | one => exact Rz_form_d.forget_l px form
  | step _ _ _ _ =>
    haveₛ⟨_,χ,read⟩ := form
    exact ⟨_,χ.forget_l px,read⟩

end YesMetaZFC.SetTheory.InnerModel
