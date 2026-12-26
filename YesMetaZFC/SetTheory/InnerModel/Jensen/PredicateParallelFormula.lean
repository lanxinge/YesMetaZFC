import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFormula

/-! # 两个结构中共用的一级公式
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S d f g i x A h q p u v η χ m B K : M.Domain}
variable {l : M.Domain}

variable {Jp : kpair_convention_l.Interpretation M} (sx : Spred_d Jp c X A R) (sy : Spred_d Jp e Y B S)
    {l m : Nat} {Φ Ψ Φ' Ψ' : (Fin l → M.Domain) → Prop}

/-- 在两个结构中解释同一条无额外参数的一级公式，分别记录它在两边的外部读法。 -/
def Rj_form_d (Φ Ψ : (Fin l → M.Domain) → Prop) : Prop :=
  ∃ φ : Formula 1 l, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    (∀ η : Env (smdl_structure_l Jp (R := R) sx.1.2.1) l,
      Formula.satisfies η φ ↔ Φ (fun i => (η.bound i).val)) ∧
    (∀ η : Env (smdl_structure_l Jp (R := S) sy.1.2.1) l,
      Formula.satisfies η φ ↔ Ψ (fun i => (η.bound i).val))

variable {sx sy}

theoremₛ Rj_form_d.left_l (h : Rj_form_d sx sy Φ Ψ) : Rp_form_d sx Φ := by
  haveₛ⟨φ,pr,hc,src,_⟩ := h
  exact ⟨φ,pr,hc,src⟩

theoremₛ Rj_form_d.congr_l (h : Rj_form_d sx sy Φ Ψ)
    (left : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Φ' v))
    (right : ∀ v, (∀ i, M.mem (v i) Y) → (Ψ v ↔ Ψ' v)) : Rj_form_d sx sy Φ' Ψ' := by
  haveₛ⟨φ,pr,hc,src,dst⟩ := h
  exact ⟨φ,pr,hc,fun η => (src η).trans (left _ fun i => (η.bound i).property),
    fun η => (dst η).trans (right _ fun i => (η.bound i).property)⟩

theoremₛ Rj_form_d.rename_l (h : Rj_form_d sx sy Φ Ψ) (f : Fin l → Fin m) :
    Rj_form_d sx sy (fun v => Φ (fun i => v (f i))) (fun v => Ψ (fun i => v (f i))) := by
  haveₛ⟨φ,pr,hc,src,dst⟩ := h
  exact ⟨φ.rename f,pr.bind_l (fun i => .bound (f i)),(Definitional.Formula.freeClosed_rename f φ).mpr hc,
    fun η => (Formula.satisfies_rename ..).trans (src (η.reindex f)),
    fun η => (Formula.satisfies_rename ..).trans (dst (η.reindex f))⟩

theoremₛ Rj_form_d.and_l (h : Rj_form_d sx sy Φ Ψ) (g : Rj_form_d sx sy Φ' Ψ') :
    Rj_form_d sx sy (fun v => Φ v ∧ Φ' v) (fun v => Ψ v ∧ Ψ' v) := by
  haveₛ⟨φ,p,c,src,dst⟩ := h
  haveₛ⟨ψ,q,d,left,right⟩ := g
  haveₛ⟨χ,pr,hc,law⟩ := pr_s1_conj_l.{u} p c q d
  exact ⟨χ,pr,hc,fun η => (law η).trans (and_congr (src η) (left η)),
    fun η => (law η).trans (and_congr (dst η) (right η))⟩

private theorem rj_ex_l (hs : Spred_d Jp c X A R)
    {φ : Formula 1 (l+1)} {Φ : (Fin (l+1) → M.Domain) → Prop}
    (read : ∀ η : Env (smdl_structure_l Jp (R := R) hs.1.2.1) (l+1),
      Formula.satisfies η φ ↔ Φ (fun i => (η.bound i).val))
    (η : Env (smdl_structure_l Jp (R := R) hs.1.2.1) l) :
    Formula.satisfies η (.existsE φ) ↔ ∃ x, M.mem x X ∧ Φ (Fin.cases x (fun i => (η.bound i).val)) := by
  rw [Formula.satisfies_exists_iff]
  have law (x : {x // M.mem x X}) : Formula.satisfies (η.push x) φ ↔
      Φ (Fin.cases x.val (fun i => (η.bound i).val)) :=
    (read _).trans (iff_of_eq (congrArg Φ (funext (Fin.cases rfl fun _ => rfl))))
  exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,(law _).mp h⟩,
    fun ⟨x,xx,h⟩ => ⟨⟨x,xx⟩,(law _).mpr h⟩⟩

theoremₛ Rj_form_d.ex_l {Φ Ψ : (Fin (l+1) → M.Domain) → Prop} (h : Rj_form_d sx sy Φ Ψ) :
    Rj_form_d sx sy (l := l) (fun v => ∃ x, M.mem x X ∧ Φ (Fin.cases x v))
      (fun v => ∃ x, M.mem x Y ∧ Ψ (Fin.cases x v)) := by
  haveₛ⟨φ,pr,hc,src,dst⟩ := h
  exact ⟨.existsE φ,.existsE pr,hc,rj_ex_l sx src,rj_ex_l sy dst⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rj_delta_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (φ : Formula 1 l) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (read : ∀ η : Env M l, Formula.satisfies η φ ↔ Φ η.bound) :
    Rj_form_d sx sy Φ Φ := by
  exact ⟨pr_base_m φ,.bounded (.pure hd),pr_base_closed_l φ hc,
    fun η => (pr_base_sat_l _ k sx tx η φ hd).trans (read _),
    fun η => (pr_base_sat_l _ k sy ty η φ hd).trans (read _)⟩

end YesMetaZFC.SetTheory.InnerModel
