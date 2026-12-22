import YesMetaZFC.Model.SetTheory.LevyReflection.PredicateRestriction
import YesMetaZFC.SetTheory.Card.FiniteAdmissible

/-! # 同时反射多个集合结构的小传递模型

保留给定的小参数族、附加的有限个集合和指定反射公式。
同一张逆坍塌图在所有成对捕获的载体、谓词上都有完整初等限制。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {ω μ χ θ P L C T X Y A B j N V f c R d S J U H e g t x y : M.Domain}
variable {Φ : List Lr_formula}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "chart" => (⟨5,lr_chart_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4),
  by simp -implicitDefEqProofs⟩ : Lr_formula)

def Lr_sections_d (l : M.Models KP) (ω j : M.Domain) : Prop :=
  ∀ ⦃X Y A B⦄, Rd_entry_d X Y j → Rd_entry_d A B j → (∃ y, M.mem y Y) → M.MemberSubset B Y →
    ∃ f, M.IsRestrictionOf (kp_pair_l l) f j X ∧ Spred_emb_d (kp_pair_l l) ω X A Y B f

theoremₛ ZFC.lr_predicates_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (small : M.CardinalLessOrEqual I A μ) (L₀ : List M.Domain) (Φ : List Lr_formula) :
    ∃ N j, Lr_map_d k ω N j Φ ∧ M.CardinalLessOrEqual I N μ ∧ Lr_trace_d k ω μ j ∧
      (∀ y, M.mem y A ∨ y ∈ L₀ → ∃ x, Rd_entry_d x y j) ∧ Lr_sections_d k ω j := by
  obtain_dep ⟨θ,next⟩ := ZF.exists_hartogsNumber Z I μ
  obtain_dep ⟨P,L,C,H,prod,ops,codes,tr,size,wh,lh,ch⟩ := scode_container_l CM hw inf next
  obtain_dep ⟨D,fin,list⟩ := kp_finite_of_list_l k hw L₀
  obtain_dep ⟨_,dw⟩ := ZF.finite_countable_l I Z hw fin
  obtain_dep ⟨_,wm⟩ := inf.2
  obtainₛ U,add := ⟪A ∪ D⟫
  obtainₛ V,join := ⟪H ∪ U⟫
  have um := ZF.infinite_union_two_l I Z hw inf small (ZF.exists_compositionInjection Z I dw wm) add
  have bound := ZF.infinite_union_two_l I Z hw inf size um join
  have hv x hx := (join x).mpr (.inl hx)
  obtain_dep ⟨N,j,m,count,trace,hit⟩ := ZFC.lr_small_model_l CM hw inf (chart :: Φ) bound
    (fun i iw => hv i (tr _ wh _ iw)) (hv _ wh)
  have fix := (m.fixed_l Z hw tr (fun y yh => (hit y (hv _ yh)).imp (fun _ h => h.2))).2
  refine ⟨N,j,m.small_l (fun _ hp => List.mem_cons_of_mem _ hp),count,trace,?_,?_⟩
  · intro y hy
    exact (hit y ((join y).mpr (.inr ((add y).mpr (hy.imp_right (list y).mpr))))).imp fun _ h => h.2
  · intro X Y A B xy ab ne sub
    exact m.predicate_l Z hw (List.mem_cons_self ..) prod ops codes tr fix wh lh ch xy ab ne sub

end YesMetaZFC.SetTheory
