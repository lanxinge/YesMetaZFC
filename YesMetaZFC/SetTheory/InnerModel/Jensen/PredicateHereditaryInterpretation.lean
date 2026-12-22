import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary
import YesMetaZFC.Model.SetTheory.Internal.QuotientRestriction

/-! # 遗传大小截面的带谓词解释

在较高层内，传递容器和编号都是普通存在量词的见证。
只增加一个命名 κ 的参数，就能把解释限制到遗传大小截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {e c' S : M.Domain}

private set_predicate Ra_envelope_d / ra_envelope_m (κ x T f) in M using (Extensional M) :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧ Co_inj0_d(T,κ,f)⟫

variable (src : Spred_d I c E P R)
local_alias "N" => smdl_structure_l I (R := R) src.1.2.1

private theoremₛ ra_hered_formula_l (tr : M.TransitiveSet E) (i : N.Domain) :
    ∃ p : Formula 1 2, p.FreeClosed ∧ ∀ x : N.Domain,
      Formula.satisfies (⟨Fin.cases x (fun _ => i),fun _ => i⟩ : Env N 2) p ↔ Ra_hered_d i.val E x.val := by
  let q : Formula 1 4 := ra_envelope_m (.bound 3) (.bound 2) (.bound 1) .newest
  have closed : q.FreeClosed := by simp -implicitDefEqProofs [q]
  have dq : q.IsDelta0 := .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (co_inj0_delta_l ..))
  refine ⟨.existsE (.existsE (pr_base_m q)),pr_base_closed_l _ closed,fun x => ?_⟩
  let ρ : Env N 2 := ⟨Fin.cases x (fun _ => i),fun _ => i⟩
  have read (T f : N.Domain) : Formula.satisfies ((ρ.push T).push f) (pr_base_m q) ↔
      Ra_envelope_d i.val x.val T.val f.val := by
    apply (pr_base_sat_l I k src tr _ q dq).trans
    exact ra_envelope_sat_l Z.1 ..
  change Formula.satisfies ρ _ ↔ _
  simp only [Formula.satisfies_exists_iff,read]
  exact ⟨fun ⟨T,f,tr,xt,h⟩ => ⟨T.val,T.property,tr,xt,f.val,f.property,h⟩,
    fun ⟨T,te,tr,xt,f,fe,h⟩ => ⟨⟨T,te⟩,⟨f,fe⟩,tr,xt,h⟩⟩

theoremₛ Spred_d.hereditary_interpret_l {L : Structure.{u}} {n}
    {D : UnarySchema n} {G : BinarySchema n} {ρ : Env L n} {name : L.Domain → M.Domain → Prop}
    (dst : Spred_d I c' U Q S) (tr : M.TransitiveSet E)
    (pe : Ra_cut_d B E P) (qu : Ra_cut_d B U Q) (ke : M.mem κ E)
    (sel : ∀ x, M.mem x U ↔ Ra_hered_d κ E x)
    (read : Iq_read_d (N := N) D G ρ (fun z x => name z x.val)) :
    ∃ a : L.Domain, name a κ ∧ ∃ D' G',
      Iq_read_d (N := smdl_structure_l I (R := S) dst.1.2.1) D' G' (ρ.push a) (fun z x => name z x.val) := by
  let J := smdl_structure_l I (R := S) dst.1.2.1
  have ue : M.MemberSubset U E := by
    intro x xu
    obtain_dep ⟨T,te,_,xt,_⟩ := (sel x).mp xu
    exact tr T te x xt
  let lift : J.Domain → N.Domain := fun x => ⟨x.val,ue _ x.property⟩
  have mem (x y : J.Domain) : J.mem x y ↔ N.mem (lift x) (lift y) := by
    have same : M.mem x.val Q ↔ M.mem x.val P :=
      ⟨fun h => pe.2 _ (lift x).property (qu.1 _ h).2,fun h => qu.2 _ x.property (pe.1 _ h).2⟩
    apply (dst.2.2 x.val y.val).trans
    apply ((and_iff_right x.property).trans (and_iff_right y.property)).trans
    exact (or_congr Iff.rfl (and_congr Iff.rfl same)).trans ((src.2.2 x.val y.val).trans
      ((and_iff_right (lift x).property).trans (and_iff_right (lift y).property))).symm
  let i : N.Domain := ⟨κ,ke⟩
  obtain_dep ⟨a,ai⟩ := read.onto i
  obtain_dep ⟨p,cp,holds⟩ := ra_hered_formula_l Z src tr i
  refine ⟨a,ai,read.induced_l lift mem ai p cp fun x => (holds x).trans ((sel x.val).symm.trans ?_)⟩
  exact ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩,fun ⟨y,e⟩ => (congrArg Subtype.val e : y.val = x.val) ▸ y.property⟩

end YesMetaZFC.SetTheory.InnerModel
