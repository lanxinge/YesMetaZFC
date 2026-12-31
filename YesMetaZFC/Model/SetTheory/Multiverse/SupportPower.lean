import YesMetaZFC.Model.SetTheory.Multiverse.WorldModel
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 限制参数依赖关系的超幂

任意有限组代表只要有共同的依赖界，逐点为参数元组选取见证就仍满足
这个界。这里用原生多排序的 Tarski–Vaught 判据，再回到集合论的公式。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel FirstOrderSemantics
open YesMetaZFC.Model Logic.FirstOrder
attribute [local implicit_reducible] SetTheory.signature
universe u

/-- 每个级别指定代表必须保留的等同关系。任意两级可共同提升。 -/
structure SupportSystem_l (I : Type) where
  Level : Type
  inhabited : Nonempty Level
  rel : Level → I → I → Prop
  join : ∀ a b, ∃ c, ∀ i j, rel c i j → rel a i j ∧ rel b i j

namespace SupportSystem_l
variable {I : Type} (S : SupportSystem_l I) (M : SetTheory.Structure.{u}) (D : Filter I)

defₛ Respects_l {α : Type u} (f : I → α) : Prop :=
  ∃ a, ∀ i j, S.rel a i j → f i = f j

theoremₛ const_l {α : Type u} (x : α) : S.Respects_l (fun _ => x) := by
  obtain ⟨a⟩ := S.inhabited
  exact ⟨a,fun _ _ _ => rfl⟩

noncomputable abbrev raw := Ultrapower.structure_m (model_l M) D
private noncomputable abbrev prod_m (I : Type) :=
  ReducedProduct.product_m (fun _ : I => model_l M) (Ultrapower.nonempty_m (model_l M))

noncomputable def cls_l (f : I → M.Domain) : (raw M D).Carrier .set :=
  Germ_l.class_l (A := fun _ => M.Domain) D f

noncomputable def sub_l : Substructure_m (raw M D) where
  carrier _ x := ∃ f, S.Respects_l f ∧ cls_l M D f = x
  nonempty _ := by
    obtain ⟨b⟩ := M.nonempty
    exact ⟨_,_,S.const_l b,rfl⟩
  closed f := nomatch f

noncomputable abbrev world_l := reduct (S.sub_l M D).structure_m

noncomputable def point_l {f : I → M.Domain} (h : S.Respects_l f) : (S.world_l M D).Domain :=
  ⟨cls_l M D f, f, h, rfl⟩

noncomputable def diag_l (x : M.Domain) : (S.world_l M D).Domain :=
  S.point_l M D (S.const_l x)

theoremₛ member_l {f g : I → M.Domain} (a : S.Respects_l f) (b : S.Respects_l g) :
    (S.world_l M D).mem (S.point_l M D a) (S.point_l M D b) ↔
      D.sets (fun i => M.mem (f i) (g i)) :=
  ReducedProduct.relation_class_m (fun _ : I => model_l M) D (Ultrapower.nonempty_m (model_l M))
    .membership (.cons f (.cons g .nil))

theoremₛ eq_l {f g : I → M.Domain} (a : S.Respects_l f) (b : S.Respects_l g) :
    S.point_l M D a = S.point_l M D b ↔ D.sets (fun i => f i = g i) :=
  Iff.trans ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩
    (Germ_l.class_eq_l (A := fun _ => M.Domain) D f g)

theoremₛ rep_l (x : (S.world_l M D).Domain) :
    ∃ f : I → M.Domain, ∃ a : S.Respects_l f, S.point_l M D a = x := by
  obtain ⟨f,a,eq⟩ := x.property
  exact ⟨f,a,Subtype.ext eq⟩

private theorem witness_l : Ultrapower.Witness_m (model_l M) D :=
  ReducedProduct.witness_of_choice_m (fun _ : I => model_l M) D
    (fun _ _ h => Classical.axiomOfChoice h) (Ultrapower.nonempty_m (model_l M))

private theorem assignments_l (Γ : SortContext ℒ) (v : Assignment (raw M D) Γ)
    (ok : ∀ {s} (i : Variable Γ s), (S.sub_l M D).carrier _ (v i)) :
    ∃ a, ∃ w : Assignment (prod_m M I) Γ,
      (∀ {s} (i : Variable Γ s), cls_l M D (w i) = v i) ∧
      ∀ i j, S.rel a i j → ∀ {s} (r : Variable Γ s), w r i = w r j := by
  induction Γ with
  | nil =>
    obtain ⟨a⟩ := S.inhabited
    let emp : Assignment (prod_m M I) [] := fun i => nomatch i
    refine ⟨a,@emp,?_,?_⟩
    · intro s i; cases i
    · intro _ _ _ s i; cases i
  | cons s Γ ih =>
    obtain ⟨f,⟨a,p⟩,q⟩ := ok (.here (s := s))
    obtain ⟨b,w,r,t⟩ := ih (fun i => v (.there i)) (fun i => ok (.there i))
    obtain ⟨c,common⟩ := S.join a b
    refine ⟨c,Assignment.push (sort := s) f w,?_,?_⟩
    · intro s i
      cases i with
      | here => exact q
      | there i => exact r i
    · intro i j ij s x
      cases x with
      | here => exact p _ _ (common i j ij).1
      | there x => exact t _ _ (common i j ij).2 x

private noncomputable abbrev project_l (I : Type) (i : I) :=
  ReducedProduct.projection_m (fun _ : I => model_l M) (Ultrapower.nonempty_m (model_l M)) i

private noncomputable abbrev quot_l :=
  ReducedProduct.quotient_m (fun _ : I => model_l M) D (Ultrapower.nonempty_m (model_l M))

variable {D} (uD : D.IsUltrafilter)
include uD

/-- 受限超幂是完整超幂的初等子结构。参数皆有共同的依赖界，
选取存在见证时只读参数元组，从而不引入新的坐标。 -/
theoremₛ elementary_sub_l : (S.sub_l M D).Elementary_m := by
  apply (S.sub_l M D).tarski_vaught_m.mpr
  intro b f s φ ρ par ex
  obtain ⟨c,v,lv,hv⟩ := S.assignments_l M D b ρ.boundVal par.1
  obtain ⟨d,w,lw,hw⟩ := S.assignments_l M D f ρ.freeVal par.2
  obtain ⟨a,common⟩ := S.join c d
  let σ : Logic.FirstOrder.Env (prod_m M I) b f := ⟨v,w⟩
  let η (i : I) := σ.map (project_l M I i).map
  have eq : σ.map (quot_l M D).map = ρ := by
    apply Logic.FirstOrder.Env.ext
    · exact fun i => lv i
    · exact fun i => lw i
  have same i j (r : S.rel a i j) : η i = η j := by
    apply Logic.FirstOrder.Env.ext
    · exact fun k => hv i j (common _ _ r).1 k
    · exact fun k => hw i j (common _ _ r).2 k
  let P (e : Logic.FirstOrder.Env (model_l M) b f) (x : M.Domain) :=
    Logic.FirstOrder.Formula.satisfies (e.pushBound (sort := s) x) φ
  have pick (e : Logic.FirstOrder.Env (model_l M) b f) : ∃ y, (∃ x, P e x) → P e y := by
    by_cases h : ∃ x, P e x
    · exact h.imp fun _ p _ => p
    · obtain ⟨z⟩ := M.nonempty
      exact ⟨z,fun e => (h e).elim⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice pick
  let y i := g (η i)
  have lim : S.Respects_l y := ⟨a,fun i j h => congrArg g (same i j h)⟩
  have transfer (t : I → M.Domain) :
      Logic.FirstOrder.Formula.satisfies (ρ.pushBound (sort := s) (cls_l M D t)) φ ↔
        D.sets (fun i => P (η i) (t i)) := by
    have h := ReducedProduct.los_m (fun _ : I => model_l M) D
      (Ultrapower.nonempty_m (model_l M)) uD (witness_l M D) φ (σ.pushBound (sort := s) t)
    rw [← eq]
    have q := Logic.FirstOrder.Env.map_pushBound (quot_l M D).map σ (s := s) t
    refine Iff.trans (iff_of_eq (congrArg (fun e => Logic.FirstOrder.Formula.satisfies e φ) q.symm))
      (h.trans (D.pointwise_l ?_))
    intro i
    exact iff_of_eq (congrArg (fun e => Logic.FirstOrder.Formula.satisfies e φ)
      (Logic.FirstOrder.Env.map_pushBound (project_l M I i).map σ (s := s) t))
  obtain ⟨x,p⟩ := ex
  obtain ⟨t,e⟩ := Germ_l.exists_rep_l (A := fun _ => M.Domain) D x
  subst x
  refine ⟨cls_l M D y,⟨y,lim,rfl⟩,(transfer y).mpr ?_⟩
  exact D.upward ((transfer t).mp p) fun i hi => hg _ ⟨t i,hi⟩

theoremₛ raw_ext_l (ext : Extensional M) : Extensional (reduct (raw M D)) := by
  have p := (extensional_iff_l (M := model_l M)).mpr ext
  apply extensional_iff_l.mp
  have e := Ultrapower.diagonal_elementary_m (model_l M) D uD (witness_l M D)
    (fo_sentence SetTheory.Axioms.extensionality) Logic.FirstOrder.Env.empty
  simpa only [Logic.FirstOrder.Formula.TrueIn, Logic.FirstOrder.Env.map_empty] using
    (e.mp p)

theoremₛ models_l {T : SetTheory.Theory} (h : M.Models T) :
    (S.world_l M D).Models T := by
  have ext := raw_ext_l M uD h.1
  exact (submodel_models_l (S.sub_l M D) (S.elementary_sub_l M uD) ext T).mpr
    ((models_iff ext T).mp ((Ultrapower.models_iff_m (model_l M) D uD (witness_l M D) _).mpr
      (model_models_l h)))

/-- 对一阶式逐一给出受限超幂的 Łoś 读法。 -/
theoremₛ los_l (ext : Extensional M) {n} (φ : Definitional.Project.Formula 1 n)
    (fc : φ.FreeClosed) (ρ : SetTheory.Env (S.world_l M D) n) (σ : I → SetTheory.Env M n)
    (agree : ∀ k, (ρ.bound k).val = cls_l M D (fun i => (σ i).bound k)) :
    Definitional.Project.Formula.satisfies ρ φ ↔
      D.sets (fun i => Definitional.Project.Formula.satisfies (σ i) φ) := by
  have se : (S.sub_l M D).Elementary_m := S.elementary_sub_l M uD
  have we := raw_ext_l M uD ext
  have first := submodel_formula_l (S.sub_l M D) se we
    (submodel_extensional_l _ se we) φ fc ρ
  let τ : SetTheory.Env (reduct (prod_m M I)) n :=
    ⟨fun k i => (σ i).bound k,fun k i => (σ i).free k⟩
  let θ := native_env_l (ℳ := prod_m M I) τ
  have h := ReducedProduct.los_m (fun _ : I => model_l M) D
    (Ultrapower.nonempty_m (model_l M)) uD (witness_l M D) (fo_formula φ fc) θ
  have start := formula_correct we φ fc (θ.map (quot_l M D).map) (fun i => (ρ.free i).val)
  have e : projectEnv (θ.map (quot_l M D).map) (fun i => (ρ.free i).val) =
      submodel_env_l (S.sub_l M D) ρ := by
    apply congrArg (fun b => (⟨b,fun i => (ρ.free i).val⟩ : SetTheory.Env (reduct (raw M D)) n))
    exact funext fun k => (congrArg (cls_l M D) (native_bound_l (ℳ := prod_m M I) τ.bound k)).trans
      (agree k).symm
  rw [e] at start
  refine first.trans (start.symm.trans (h.trans (D.pointwise_l ?_)))
  intro i
  have last := formula_correct (ℳ := model_l M) ext φ fc (θ.map (project_l M I i).map) (σ i).free
  have eq : projectEnv (θ.map (project_l M I i).map) (σ i).free = σ i := by
    apply congrArg (fun b => (⟨b,(σ i).free⟩ : SetTheory.Env M n))
    exact funext fun k => congrFun (native_bound_l (ℳ := prod_m M I) τ.bound k) i
  rw [eq] at last
  exact last

theoremₛ diagonal_l (ext : Extensional M) : Pe_d (S.diag_l M D) := by
  intro n φ fc ρ
  exact (D.const_iff_l uD.1 _).symm.trans (S.los_l M uD ext φ fc
    (image_env_l (S.diag_l M D) ρ) (fun _ => ρ) (fun _ => rfl)).symm

theoremₛ diagonal_omega_l (ext : Extensional M) {ω} (hw : M.IsOmega ω) :
    (S.world_l M D).IsOmega (S.diag_l M D ω) := by
  let ρ : SetTheory.Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have p := S.diagonal_l M uD ext (Definitional.Project.Formula.isOmega .newest) (by closedₛ) ρ
  exact (Definitional.Project.Formula.satisfies_isOmega_iff _ .newest).mp
    (p.mp ((Definitional.Project.Formula.satisfies_isOmega_iff ρ .newest).mpr hw))

theoremₛ mem_diag_l {x y : M.Domain} :
    (S.world_l M D).mem (S.diag_l M D x) (S.diag_l M D y) ↔ M.mem x y :=
  (S.member_l M D (S.const_l x) (S.const_l y)).trans (D.const_iff_l uD.1 _)

end SupportSystem_l
end YesMetaZFC.SetTheory.Multiverse.SparseTrace
