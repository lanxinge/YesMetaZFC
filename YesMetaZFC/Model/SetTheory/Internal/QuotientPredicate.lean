import YesMetaZFC.Model.SetTheory.Internal.QuotientFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 给名字解释增加一份可定义谓词

结构码用对角线记谓词。先按真正的成员关系读出普通边，
再按新谓词重写对角线。原来的名字和量词域都保持不变。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {n l : Nat}
    {D : UnarySchema l} {G : BinarySchema l} {σ : Env N l}

theoremₛ Iq_def_d.or_l {R : N.Domain → M.Domain → Prop} {P Q : (Fin n → M.Domain) → Prop}
    (h : Iq_def_d σ R P) (g : Iq_def_d σ R Q) :
    Iq_def_d σ R (fun y => P y ∨ Q y) := by
  intro d a w ca cw
  obtain_dep ⟨p,cp,rp⟩ := h a w ca cw
  obtain_dep ⟨q,cq,rq⟩ := g a w ca cw
  exact ⟨.disj p q,⟨cp,cq⟩,fun ρ y ha hy => or_congr (rp ρ y ha hy) (rq ρ y ha hy)⟩

theoremₛ Iq_def_d.binary_l {R : N.Domain → M.Domain → Prop} {P : (Fin 2 → M.Domain) → Prop}
    (h : Iq_def_d σ R P) :
    ∃ ψ : BinarySchema l, ∀ x y u v, R x u → R y v →
      (ψ.denote σ x y ↔ P (Fin.cases u fun _ => v)) := by
  let a : Fin l → Term (l+2) := fun i => .bound i.succ.succ
  let w : Fin 2 → Term (l+2) := Fin.cases (.bound 1) (fun _ => .newest)
  obtain_dep ⟨q,cq,read⟩ := h a w (fun _ => rfl) (Fin.cases rfl (fun _ => rfl))
  refine ⟨⟨closedₛ[cq] q⟩,fun x y u v xu yv => ?_⟩
  simp only [schema_read]
  exact read ((σ.push x).push y) (Fin.cases u fun _ => v) (fun _ => rfl) (Fin.cases xu (fun _ => yv))

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable {X P Q c R e S : M.Domain} {name : N.Domain → M.Domain → Prop} (src : Spred_d I c X P R)
local_alias "U" => smdl_structure_l I (R := R) src.1.2.1
local_alias "Def" => Iq_def_d (N := U) σ (fun z x => name z x.val)

theoremₛ Iq_read_d.predicate_l (dst : Spred_d I e X Q S) (tr : M.TransitiveSet X)
    (read : Iq_read_d (N := U) D G σ (fun z x => name z x.val))
    (mark : Def (fun y : Fin 1 → U.Domain => M.mem (y 0).val Q)) :
    ∃ G', Iq_read_d (N := smdl_structure_l I (R := S) dst.1.2.1) D G' σ
      (fun z x => name z x.val) := by
  have member : Def (fun y : Fin 2 → U.Domain => M.mem (y 0).val (y 1).val) := by
    apply read.define_l (pr_mem_m .newest (.bound 1)) (pr_mem_closed_l _ _ rfl rfl)
    exact fun η => pr_mem_sat_l I k src η .newest (.bound 1)
  have eq : Def (fun y : Fin 2 → U.Domain => (y 0).val = (y 1).val) := by
    let p : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
    apply read.define_l (pr_base_m p) (pr_base_closed_l p (by simp [p]))
    intro η
    apply (pr_base_sat_l I k src tr η p (.atom ..)).trans
    exact Formula.satisfies_extensionalEq_iff_eq k.1 ..
  obtain_dep ⟨G',law⟩ := (member.or_l (eq.and_l (mark.subst_l (fun _ => 0)))).binary_l
  refine ⟨G',read.domain,read.onto,?_⟩
  intro x y u v xu yv
  exact (law x y u v xu yv).trans ((dst.2.2 u.val v.val).trans
    ((and_iff_right u.property).trans (and_iff_right v.property))).symm

end YesMetaZFC.SetTheory.Internal
