import YesMetaZFC.Model.Arithmetic.RCA0.DeltaExpansion
import YesMetaZFC.Model.Arithmetic.ACA0.GeneratedSets

/-! # 固定数域上的最小 RCA₀ 扩张

所有 RCA₀ 集域都包含原参数的 Δ₁ 定义。反过来，带参数的 Σ⁰₁ 归纳
自较大集域下降，所以它恰是存在同数域 RCA₀ 扩张的条件。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0.Delta
open Logic FirstOrder Logic.Arithmetic.RCA0
set_option autoImplicit false
universe u
local_alias "σ" => Logic.Arithmetic.signature_m
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
variable {M : Structure.{0,0,0,u} σ} {C F : (num_l M → Prop) → Prop} {hC : Nonempty {X // C X}} {hF : Nonempty {X // F X}}
local_alias "B" => Z2.set_structure_l M C hC
local_alias "A" => Z2.set_structure_l M F hF

/-- 数域相同、旧谓词逐个保留时，同一对定义仍描述同一外延。 -/
theorem map_def_m (inc : ∀ X, C X → F X) {X : num_l M → Prop} (d : Def_d B X) : Def_d A X := by
  obtain_dep ⟨P, c, η, hc⟩ := d
  let e := Z2.set_inclusion_l M (hC := hC) (hD := hF) inc
  refine ⟨P, c, η.map e.map, fun n => ?_⟩
  exact ⟨(ACA0.section_map_m e (fun x => ⟨x, rfl⟩) c.pos c.pos_m.arith η n).symm.trans (hc n).1,
    (ACA0.section_map_m e (fun x => ⟨x, rfl⟩) c.neg c.neg_m.arith η n).symm.trans (hc n).2⟩

theorem closed_m (h : Theory.Models B theory_m) {X : num_l M → Prop} (d : Def_d B X) : C X := by
  have hI : Theory.Models B ParamInd.theory_m := fun θ ht => h θ (ParamInd.rca_extends_m ht)
  obtain_dep ⟨P, c, η, hc⟩ := d
  obtain_dep ⟨p, _, hp, _, ep⟩ := internal_normal_forms_m.{u} c.pos_m
  obtain_dep ⟨_, q, _, hq, eq⟩ := internal_normal_forms_m.{u} c.neg_m
  let ν (n : num_l M) := η.pushFree (show (B).Carrier N from n)
  have pos (n : num_l M) : p.satisfies (ν n) ↔ X n := ((ep B hI _).1).trans (hc n).1
  have neg (n : num_l M) : q.satisfies (ν n) ↔ X n :=
    ((eq B hI _).2).trans ((not_congr (hc n).2).trans Classical.not_not)
  have ax := (Automation.ModelClosure.forall_close_iff _).mp (h _ (.comprehension p q hp hq)) η
  have same := (Formula.satisfies_forallFreeTop η (Formula.iff p q)).mpr (fun n => (pos n).trans (neg n).symm)
  obtain_dep ⟨Y, hy⟩ := (Z2.comprehension_sat_m p η).mp (ax same)
  have e : Y.val = X := funext (fun n => propext ((hy n).trans (pos n)))
  exact e ▸ Y.property

/-- 任一包含 C 的同数域 RCA₀ 模型，都包含 C 的全部 Δ₁ 定义。 -/
theorem least_m (h : Theory.Models A theory_m) (inc : ∀ X, C X → F X) {X : num_l M → Prop} (d : Def_d B X) : F X :=
  closed_m h (map_def_m inc d)

theorem restrict_m (h : Theory.Models A ParamInd.theory_m) (inc : ∀ X, C X → F X) :
    Theory.Models B ParamInd.theory_m := by
  intro θ ht
  cases ht with
  | number k =>
    have hk := h _ (.number k)
    rw [←Logic.Arithmetic.PA.Translation.number_image_m] at hk ⊢
    exact (Z2.set_image_true_m M _).mpr ((Z2.set_image_true_m M _).mp hk)
  | induction φ hφ =>
    apply (Automation.ModelClosure.forall_close_iff _).mpr
    intro η
    apply (Z2.induction_sat_m φ η).mpr
    intro hi
    let e := Z2.set_inclusion_l M (hC := hC) (hD := hF) inc
    exact Internal.induct_m h φ hφ (η.map e.map) _ (fun n =>
      (ACA0.section_map_m e (fun x => ⟨x, rfl⟩) φ hφ.arith η n).symm) hi.1 hi.2

theorem host_iff_m : (∃ (F : (num_l M → Prop) → Prop) (hF : Nonempty {X // F X}),
    (∀ X, C X → F X) ∧ Theory.Models (Z2.set_structure_l M F hF) theory_m) ↔ Theory.Models B ParamInd.theory_m := by
  refine ⟨?_, fun h => ⟨_, _, (fun _ hx => includes_m (hC := hC) hx), models_m h⟩⟩
  rintro ⟨F, hF, inc, h⟩
  exact restrict_m (hF := hF) (fun θ ht => h θ (ParamInd.rca_extends_m ht)) inc

/-- 精确判据：原集域已经满足 RCA₀，当且仅当它满足带参数归纳且对 Δ₁ 定义封闭。 -/
theorem models_iff_m : Theory.Models B theory_m ↔ Theory.Models B ParamInd.theory_m ∧ ∀ X, Def_d B X → C X := by
  refine ⟨fun h => ⟨(fun θ ht => h θ (ParamInd.rca_extends_m ht)), fun _ => closed_m h⟩, ?_⟩
  rintro ⟨h, closed⟩
  have same : Def_d B = C := funext (fun X => propext ⟨closed X, includes_m (hC := hC)⟩)
  have lift {F : (num_l M → Prop) → Prop} (hF : Nonempty {X // F X}) (e : Def_d B = F) :
      Theory.Models (Z2.set_structure_l M F hF) theory_m := by
    subst F
    exact models_m h
  exact lift hC same

end YesMetaZFC.Model.Arithmetic.RCA0.Delta
