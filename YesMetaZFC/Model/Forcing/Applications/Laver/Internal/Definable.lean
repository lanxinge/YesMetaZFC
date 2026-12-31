import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Agreement
import YesMetaZFC.Model.SetTheory.Multiverse.FiniteTests
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 同时超过同一有限参数列能定义的全部预测器

先在地模型内部把一族内部有限的函数逐点一起界住。
在可计算饱和的地模型中，用有限见证集命中每个可定义的非空预测器族。
整个过程只有一个最终截止点，不对外部可数多个截止点取上确界。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project SetTheory.Multiverse FirstOrderSemantics
universe u
variable {M : Structure.{u}} {I : kpair_convention_l.Interpretation M}
  {ω J F B R Y : M.Domain} {U : M.Domain → Prop}

theoremₛ finite_predictors_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (fin : Finite_d I ω Y) (fn : ∀ g, M.mem g Y → M.IsSetFunctionFromTo I g F ω) :
    ∃ H, M.IsSetFunctionFromTo I H F ω ∧ ∀ t h, M.PairMember I t h H →
      ∀ g, M.mem g Y → ∀ y, M.PairMember I t y g → M.mem y h := by
  have z := ZFC.models_zf_l Z
  letₛ A := ⟪t, h ∈ (F ∪ ω as W) | ∀ g ∈ Y, ∀ y, ⟨t, y⟩[_] ∈ g → y ∈ h⟫ using I with hA, rel
  apply pick_l Z hW rel
  intro t ft
  letₛ D := ⟪y ∈ ω | ∃ g ∈ Y, ⟨t, y⟩[_] ∈ g⟫ using I
  have sub : M.MemberSubset D ω := fun y h => ((hD y).mp h).1
  have inD g (a : M.mem g Y) y (p : M.PairMember I t y g) : M.mem y D :=
    (hD y).mpr ⟨(fn g a).output_mem_of_pairMember p,g,a,p⟩
  let ρ : Env M 1 := ⟨fun _ => t,fun _ => t⟩
  let φ : BinarySchema 1 := {code := closedₛ set! (y g t) ⟪⟨t, y⟩[kpair_convention_l] ∈ g⟫}
  have link g y : φ.denote ρ g y ↔ M.PairMember I t y g := by
    simp only [schema_eval,φ,Formula.satisfies_orderedPairMem_iff I]
    rfl
  have small : Finite_d I ω D := by
    refine ZF.finite_defined_image_l I z hw fin φ ρ ?_ ?_ ?_
    · intro g a
      obtain ⟨y,_,p⟩ := (fn g a).2.2 _ ft
      exact ⟨y,(link _ _).mpr p⟩
    · intro g a i j b c
      exact (fn g a).1.2 _ _ _ ((link _ _).mp b) ((link _ _).mp c)
    · intro y
      constructor
      · intro h
        obtain ⟨_,g,a,p⟩ := (hD y).mp h
        exact ⟨g,a,(link _ _).mpr p⟩
      · rintro ⟨g,a,p⟩
        exact inD g a y ((link _ _).mp p)
  obtain ⟨h,w,d⟩ := ZF.finite_nat_bound_l I z hw small sub
  exact ⟨h,w,fun g a y p => d _ (inD g a y p)⟩

variable {Δ : Logic.FirstOrder.SortContext ℒ}
local_alias "s" => SetSort.set

/-- 只看在候选集 X 内唯一指定某个对象的公式。所有公式及参数个数均在外部标准。 -/
defₛ Named_l (η : Logic.FirstOrder.Env (model_l M) [] Δ) (X g : M.Domain) : Prop :=
  M.mem g X ∧ ∃ φ : Logic.FirstOrder.Formula ℒ [s] Δ,
    φ.satisfies (η.pushBound g) ∧ ∀ y, M.mem y X → φ.satisfies (η.pushBound y) → y = g

/-- H 严格界住每个可定义的非空规则族中的至少一条规则，特别界住每个唯一解。 -/
theoremₛ predictor_bound_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    {X} (space : M.IsFunctionSpace I X F ω) :
    ∃ H, M.IsSetFunctionFromTo I H F ω ∧ ∀ t h, M.PairMember I t h H →
      ∀ g, Named_l η X g → ∀ y, M.PairMember I t y g → M.mem y h := by
  obtain ⟨Y,sub,fin,cover⟩ := FiniteTests.cover_l (ZFC.models_zf_l Z) hw I sat η X
  obtain ⟨H,fn,bound⟩ := finite_predictors_l Z hw fin (fun g h => (space _).mp (sub g h))
  refine ⟨H,fn,fun t h p g named => ?_⟩
  obtain ⟨gx,φ,value,unique⟩ := named
  obtain ⟨u,uy,ok⟩ := cover φ ⟨g,gx,value⟩
  obtain rfl := unique u (sub u uy) ok
  exact bound t h p u uy

/-- 先量化内部截止点，再量化标准公式。每个预测器可读此前的整个历史。 -/
theoremₛ Lv_site_d.named_tail_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (all : Lp_family_d I ω J F B) (G : Generic_d M B R B U)
    (sat : Mv_saturated_d (model_l M)) (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    {X} (space : M.IsFunctionSpace I X F ω) :
    ∃ m, M.mem m ω ∧ ∀ i t k, Lp_step_l I ω J F U i t k → ¬ M.mem i m →
      ∀ g, Named_l η X g → ∀ y, M.PairMember I t y g → M.mem y k := by
  obtain ⟨H,fn,bound⟩ := predictor_bound_l Z site.1 sat η space
  obtain ⟨m,hm,large⟩ := site.dominate_history_l Z all G fn
  have ord := site.1.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))
  refine ⟨m,hm,fun i t k step late g named y p => ?_⟩
  obtain ⟨_,hk,ft,_⟩ := step.history_l site Z
  obtain ⟨h,_,th⟩ := fn.2.2 t ft
  exact (ord.mem hk).transitive h (large _ _ _ _ step late th) _ (bound t h th g named y p)

end YesMetaZFC.Model.Forcing.Internal.Laver
