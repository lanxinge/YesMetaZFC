import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaValues
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTruth

/-! # 没有隐藏集合参数的一级公式运算
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X c R f i x n h q p u η χ B N l : M.Domain}

variable {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
local_alias "N" => smdl_structure_l I (R := R) hs.1.2.1

/-- 不附加任何集合常量的一级关系，允许的参数必须明列为实参。
这使得标准参数证明中不能暗中带入另外的生成参数。 -/
def Rp_form_d {l : Nat} (Φ : (Fin l → M.Domain) → Prop) : Prop :=
  ∃ φ : Formula 1 l, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ η : Env N l, Formula.satisfies η φ ↔ Φ (fun i => (η.bound i).val)

theoremₛ rp_closed_l : Rdf_closed_d X (fun {_} => Rp_form_d hs) := by
  constructor
  · rintro _ _ _ ⟨φ,s1,hc,read⟩ eq
    exact ⟨φ,s1,hc,fun η => (read η).trans (eq _ fun i => (η.bound i).property)⟩
  · rintro _ _ _ ⟨φ,s1,hc,read⟩ f
    exact ⟨φ.rename f,s1.bind_l (fun i => .bound (f i)),(Definitional.Formula.freeClosed_rename f φ).mpr hc,
      fun η => (Formula.satisfies_rename ..).trans (read (η.reindex f))⟩
  · rintro _ _ _ ⟨φ,s1,hc,read⟩ ⟨ψ,p,q,more⟩
    haveₛ⟨χ,pr,cl,law⟩ := pr_s1_conj_l.{u} s1 hc p q
    exact ⟨χ,pr,cl,fun η => (law η).trans (and_congr (read η) (more η))⟩
  · rintro n Φ ⟨φ,s1,hc,read⟩
    refine ⟨.existsE φ,.existsE s1,hc,fun η => (Formula.satisfies_exists_iff ..).trans ?_⟩
    have law (x : N.Domain) : Formula.satisfies (η.push x) φ ↔
        Φ (Fin.cases x.val (fun i => (η.bound i).val)) :=
      (read _).trans (iff_of_eq (congrArg Φ (funext (Fin.cases rfl fun _ => rfl))))
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,(law _).mp h⟩,
      fun ⟨x,xx,h⟩ => ⟨⟨x,xx⟩,(law _).mpr h⟩⟩

/-- 关系类在换元、存在、合取下封闭，并包含不带集合常量的一级公式。
编号、重值和逐位核验只用到这些运算。 -/
structure Rdf_pure_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (L : {n : Nat} → ((Fin n → M.Domain) → Prop) → Prop) : Prop extends Rdf_closed_d X L where
  lift : ∀ {n} {Φ : (Fin n → M.Domain) → Prop}, Rp_form_d hs Φ → L Φ

theoremₛ rp_rules_l : Rdf_pure_d hs (fun {_} => Rp_form_d hs) := ⟨rp_closed_l hs,id⟩

theoremₛ rs_rules_l : Rdf_pure_d hs (fun {_} => Rs_def_d hs) := by
  refine ⟨rs_closed_l hs,?_⟩
  rintro n Φ ⟨φ,pr,hc,read⟩
  refine (rs_sat_def_l hs pr hc).congr_l fun v inside => ?_
  haveₛ⟨x,xx⟩ := hs.1.2.1
  let η : Env N n := ⟨fun i => ⟨v i,inside i⟩,fun _ => ⟨x,xx⟩⟩
  exact (rs_sat_iff_l hs hc η).trans (read η)

variable (Z : M.Models ZF)
include Z

variable (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X B R)
include model

theoremₛ rp_delta_l (tr : M.TransitiveSet X) {l : Nat} {Φ : (Fin l → M.Domain) → Prop}
    (φ : Formula 1 l) (hd : φ.IsDelta0) (hc : φ.FreeClosed)
    (read : ∀ η : Env M l, Formula.satisfies η φ ↔ Φ η.bound) :
    Rp_form_d (I := kp_pair_l (ZF.modelsKP Z)) model Φ := by
  refine ⟨pr_base_m φ,.bounded (.pure hd),pr_base_closed_l φ hc,?_⟩
  exact fun η => (pr_base_sat_l _ (ZF.modelsKP Z) model tr η φ hd).trans (read _)

end YesMetaZFC.SetTheory.InnerModel
