import YesMetaZFC.SetTheory.Axioms.ZFCMinus
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalCollection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateModel

/-! # 局部后继层的 ZFC⁻ 模型

旧层 X 属于与之有相同 κ 子集的层 U 时，可在 U 内对 X 上的公式相对化。
这里合并全分离、全收集和原层内的选择集，在外部只假设 ZF。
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
variable (hw : M.IsOmega ω) (lk : M.IsLimitOrdinal κ) (lim : M.IsLimitOrdinal θ) (lx : Ja_value_d A θ X)
    (ht : Ra_height_d θ X) (kt : M.mem κ θ) (small : Ra_local_size_d κ θ X)
    (s : Ra_power_cut_d A θ X κ c U)
include Z hw lk lim lx ht kt small s
variable (xu : M.mem X U) (ne : Nonempty {x // M.mem x X})
local_alias "N" => rt_model_l X ne
include xu

omit hw lk lim lx ht kt small s xu in
private theoremₛ ja_set_choice_l (oa : M.IsOrdinal a) (lev : Ja_value_d A a X) :
    N.SatisfiesSentence Axioms.choice := by
  have tr := ja_value_trans_l K lev
  have ext := rt_model_ext_l Z.1 tr ne
  rw [Structure.satisfiesSentence_iff]
  intro e
  simp only [Axioms.choice, Sentence.ofFormula, Formula.satisfies_forall_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, Formula.extensionalNe,
    Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq ext,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  intro D h
  have sub := tr D.val D.property
  haveₛ⟨B,bx,_,pick⟩ := ja_choice_set_l Z A oa lev D.property (fun y yd => by
    haveₛ⟨x,xy⟩ := h.1 ⟨y,sub y yd⟩ yd
    exact ⟨x.val,xy⟩) (by
      rintro u ud v vd neq ⟨w,wu,wv⟩
      exact h.2 ⟨u,sub u ud⟩ ud ⟨v,sub v vd⟩ vd (fun eq => neq (congrArg Subtype.val eq))
        ⟨⟨w,tr u (sub u ud) w wu⟩,wu,wv⟩)
  refine ⟨⟨B,bx⟩,fun y yd => ?_⟩
  haveₛ⟨x,q,only⟩ := pick y.val yd
  exact ⟨⟨x,tr B bx x q.1⟩,q,fun z h => Subtype.ext (only z.val h)⟩

omit lk lim lx ht kt small s xu in
/-- 模型公理中随取层方式而变的只有两条模式。
无论按内部后继还是按临界点截取，选择集都由该层自身的良序提供。 -/
theoremₛ ja_level_model_l (oa : M.IsOrdinal a) (lev : Ja_value_d A a X)
    (wx : M.mem ω X) (sep : Sep_schema_d N)
    (col : ∀ {n} (φ : BinarySchema n) (e : Env N n) (d : N.Domain),
      (∀ x : N.Domain, N.mem x d → ∃ y : N.Domain, φ.denote e x y) →
        ∃ b : N.Domain, ∀ x : N.Domain, N.mem x d → ∃ y : N.Domain, N.mem y b ∧ φ.denote e x y) :
    N.Models ZFCMinus := by
  have tr := ja_value_trans_l K lev
  have cl := (ja_value_closed_l K oa lev).1
  have ext := rt_model_ext_l Z.1 tr ne
  have same (x y : N.Domain) : N.SameMembers x y ↔ x.val = y.val :=
    ⟨fun p => congrArg Subtype.val (ext.eq_of_same_members x y p),
      fun eq => (show x = y from Subtype.ext eq) ▸ fun _ => Iff.rfl⟩
  refine ⟨ext,fun _ ax => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro e
  cases ax with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    haveₛ⟨z,zero,zw⟩ := hw.1.1
    exact (Axioms.satisfies_emptySet_iff e).mpr ⟨⟨z,tr ω wx z zw⟩,fun x => zero x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff e).mpr
    intro x y
    haveₛ⟨p,px,pair⟩ := cl.exists_l k .pair x.property y.property x.property
    exact ⟨⟨p,px⟩,fun u => (pair u.val).trans (or_congr (same u x).symm (same u y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff e).mpr
    intro x
    haveₛ⟨v,vx,un⟩ := cl.exists_l k .union x.property x.property x.property
    refine ⟨⟨v,vx⟩,fun y => (un y.val).trans ?_⟩
    exact ⟨fun ⟨b,bx,yb⟩ => ⟨⟨b,tr x.val x.property b bx⟩,bx,yb⟩,
      fun ⟨b,bx,yb⟩ => ⟨b.val,bx,yb⟩⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff e).mpr
    refine ⟨⟨ω,wx⟩,?_,fun x hx => ?_⟩
    · haveₛ⟨z,zero,zw⟩ := hw.1.1
      exact ⟨⟨z,tr ω wx z zw⟩,fun x => zero x.val,zw⟩
    · haveₛ⟨v,step,vw⟩ := hw.1.2 x.val hx
      refine ⟨⟨v,tr ω wx v vw⟩,fun y => (step y.val).trans (or_congr_right ?_),vw⟩
      exact ⟨fun h b => h b.val,fun h => (same y x).mp h ▸ fun _ => Iff.rfl⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d e).mpr
    rintro x ⟨u,ux⟩
    haveₛ⟨y,yx,min⟩ := KP.mem_minimal_exists_d k (set := x.val) ⟨u.val,ux⟩
    exact ⟨⟨y,tr x.val x.property y yx⟩,yx,fun z h => min z.val h⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff e (Axioms.Schema.separationCore φ)).mpr
    intro b
    exact (Axioms.Schema.separation_sat_iff_d _ φ).mpr (sep φ ⟨b,e⟩)
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff e (Axioms.Schema.collectionCore φ)).mpr
    intro b
    exact (Axioms.Schema.collection_sat_iff_d _ φ).mpr (col φ ⟨b,e⟩)
  | choice => exact (Structure.satisfiesSentence_iff _ _).mp (ja_set_choice_l Z ne oa lev) e

theoremₛ Ra_power_cut_d.model_l : N.Models ZFCMinus := by
  have wt := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lk.1
    (hw.subset_limitOrdinal k lk) lim.1.transitive kt
  exact ja_level_model_l Z hw ne lim.1 lx ((ht ω).mp wt).1
    (s.separation_l Z hw lim lx ht kt small xu ne)
    (s.collection_l Z hw lk lim lx ht kt small xu ne)

end YesMetaZFC.SetTheory.InnerModel
