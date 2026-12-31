import YesMetaZFC.Model.SetTheory.Multiverse.WindowPool
import YesMetaZFC.Model.SetTheory.Multiverse.WorldModel
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 一次自然数超幂中的完整窗口和内部有限表 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel FirstOrderSemantics
open YesMetaZFC.Model Logic.FirstOrder
universe u
attribute [local implicit_reducible] SetTheory.signature

namespace WindowPower
variable (M : SetTheory.Structure.{u}) (U : Filter Nat)

noncomputable abbrev world := reduct (Ultrapower.structure_m (model_l M) U)

noncomputable def point (f : Nat → M.Domain) : (world M U).Domain :=
  Germ_l.class_l (A := fun _ => M.Domain) U f

noncomputable def diag (x : M.Domain) : (world M U).Domain := point M U (fun _ => x)

theoremₛ member_l (f g : Nat → M.Domain) :
    (world M U).mem (point M U f) (point M U g) ↔ U.sets (fun i => M.mem (f i) (g i)) :=
  ReducedProduct.relation_class_m (fun _ : Nat => model_l M) U (Ultrapower.nonempty_m (model_l M))
    .membership (.cons f (.cons g .nil))

theoremₛ representative_l (x : (world M U).Domain) : ∃ f, point M U f = x :=
  Germ_l.exists_rep_l (A := fun _ => M.Domain) U x

theoremₛ same_l (f g : Nat → M.Domain) :
    point M U f = point M U g ↔ U.sets (fun i => f i = g i) :=
  Germ_l.class_eq_l (A := fun _ => M.Domain) U f g

variable {M U} (Z : M.Models ZFC) (ultra : U.IsUltrafilter)
include Z ultra

theoremₛ zfc_l : (world M U).Models ZFC :=
  gh_reduct_zfc_l _ ((Ultrapower.models_iff_m (model_l M) U ultra
    (Ultrapower.choice_witness_l _ _) _).mpr (model_models_l Z))

theoremₛ elementary_l : Pe_d (M := M) (N := world M U) (diag M U) := by
  intro n φ fc ρ
  let m := model_l M
  let δ := Ultrapower.diagonal_m m U ultra.1
  have tr := Ultrapower.diagonal_elementary_m m U ultra (Ultrapower.choice_witness_l _ _)
    (fo_formula φ fc) (native_env_l (ℳ := m) ρ)
  have origin := formula_correct (ℳ := m) Z.1 φ fc (native_env_l (ℳ := m) ρ) ρ.free
  rw [project_native_l (ℳ := m) ρ] at origin
  have target := formula_correct (ℳ := Ultrapower.structure_m m U) (zfc_l Z ultra).1 φ fc
    ((native_env_l (ℳ := m) ρ).map δ.map) (fun i => diag M U (ρ.free i))
  have eq : projectEnv ((native_env_l (ℳ := m) ρ).map δ.map) (fun i => diag M U (ρ.free i)) =
      image_env_l (M := M) (N := world M U) (diag M U) ρ := by
    apply congrArg (fun b : Fin n → (world M U).Domain =>
      (⟨b,fun i => diag M U (ρ.free i)⟩ : SetTheory.Env (world M U) n))
    exact funext (fun i => congrArg (diag M U) (native_bound_l (ℳ := m) ρ.bound i))
  rw [eq] at target
  exact origin.symm.trans (tr.trans target)

theoremₛ omega_l {ω} (hw : M.IsOmega ω) : (world M U).IsOmega (diag M U ω) := by
  let ρ : SetTheory.Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have p := elementary_l Z ultra (Definitional.Project.Formula.isOmega .newest) (by closedₛ) ρ
  exact (Definitional.Project.Formula.satisfies_isOmega_iff _ .newest).mp
    (p.mp ((Definitional.Project.Formula.satisfies_isOmega_iff ρ .newest).mpr hw))

omit Z ultra in
theoremₛ uniform_lt_l {α : Type} {U : Filter α} (ultra : U.IsUltrafilter)
    (k : Nat) (P : Nat → α → Prop)
    (h : U.sets (fun n => ∃ i, i < k ∧ P i n)) : ∃ i, i < k ∧ U.sets (P i) := by
  induction k with
  | zero =>
    exact ((U.const_iff_l ultra.1 False).mp (U.upward h
      (fun _ ⟨_,l,_⟩ => Nat.not_lt_zero _ l))).elim
  | succ k ih =>
    have t : U.sets (fun n => (∃ i, i < k ∧ P i n) ∨ P k n) := by
      apply U.upward h
      rintro n ⟨i,lt,p⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
      · exact Or.inr p
      · exact Or.inl ⟨i,l,p⟩
    rcases (U.or_iff_l ultra _ _).mp t with a | b
    · obtain ⟨i,l,w⟩ := ih a
      exact ⟨i,Nat.lt_succ_of_lt l,w⟩
    · exact ⟨k,Nat.lt_succ_self _,b⟩

variable {ω : M.Domain} {h : Nat → M.Domain} (hw : M.IsOmega ω)
  (marks : Marks_l M ω h) (tail : ∀ k, U.sets (fun n => k ≤ n))

omit Z in
theoremₛ increasing_l (m : Marks_l M ω h) :
    Increasing_l (world M U) (diag M U ω) (fun i => diag M U (h i)) := by
  constructor
  · exact fun n => (member_l M U _ _).mpr ((U.const_iff_l ultra.1 _).mpr (m.inside n))
  · exact fun i j ij => (member_l M U _ _).mpr ((U.const_iff_l ultra.1 _).mpr (m.inc _ _ ij))

include hw marks tail in
omit ultra in
theoremₛ height_l :
    (world M U).mem (point M U h) (diag M U ω) ∧
    ∀ i, M.mem i ω → (world M U).mem (diag M U i) (point M U h) := by
  refine ⟨(member_l M U _ _).mpr (U.upward U.univ_mem (fun i _ => marks.inside i)),?_⟩
  intro i iw
  obtain ⟨k,ik⟩ := marks.high _ iw
  apply (member_l M U _ _).mpr
  apply U.upward (tail (k+1))
  intro n l
  exact ((hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))).mem (marks.inside n)).transitive
    _ (marks.inc _ _ l) _ ik

include hw marks tail in
/-- 每一列都在同一个内部高度以下。旧窗口内即便有新点也不会造成多余的差异。 -/
theoremₛ mask_l (r : Nat → Prop) :
    ∃ T : Nat → M.Domain, (∀ n x, M.mem x (T n) ↔ ∃ k, k < n ∧ r k ∧ h k = x) ∧
      (world M U).MemberSubset (point M U T) (point M U h) ∧
      ∀ k y, (world M U).mem y (diag M U (h k)) →
        ((world M U).mem y (point M U T) ↔ ∃ i, i < k ∧ r i ∧ diag M U (h i) = y) := by
  let z := ZFC.models_zf_l Z
  obtain ⟨T,code⟩ := Classical.axiomOfChoice (finite_code_l z r h)
  refine ⟨T,code,?_,?_⟩
  · intro y
    obtain ⟨f,rfl⟩ := representative_l M U y
    intro m
    apply (member_l M U _ _).mpr
    apply U.upward ((member_l M U _ _).mp m)
    intro n p
    obtain ⟨i,l,_,e⟩ := (code n _).mp p
    exact e ▸ marks.inc _ _ l
  · intro k y
    obtain ⟨f,rfl⟩ := representative_l M U y
    intro hy
    constructor
    · intro m
      have bounded : U.sets (fun n => ∃ i, i < k ∧ r i ∧ h i = f n) := by
        apply U.upward (U.inter_mem ((member_l M U _ _).mp m) ((member_l M U _ _).mp hy))
        rintro n ⟨p,q⟩
        obtain ⟨i,_,v,e⟩ := (code n _).mp p
        exact ⟨i,marks.lt_l z hw (e.symm ▸ q),v,e⟩
      obtain ⟨i,l,a⟩ := uniform_lt_l ultra k (fun i n => r i ∧ h i = f n) bounded
      exact ⟨i,l,(U.const_iff_l ultra.1 _).mp (U.upward a (fun _ p => p.1)),
        (same_l M U _ _).mpr (U.upward a (fun _ p => p.2))⟩
    · rintro ⟨i,_,v,e⟩
      rw [← e]
      exact (member_l M U _ _).mpr (U.upward (tail (i+1))
        (fun n l => (code n _).mpr ⟨i,l,v,rfl⟩))

/-- 覆盖每个外部消息，并保证表内每一行都有精确的窗口读数。
不同的行可以代表同一份消息。 -/
structure ExactTable_l (N : SetTheory.Structure.{u}) (I : kpair_convention_l.Interpretation N)
    (ν : N.Domain) (a : Nat → N.Domain) (A F : N.Domain) : Prop where
  finite : Finite_d I ν F
  cover : ∀ r : Nat → Prop, ∃ Y, N.mem Y F ∧ ExactWindows_l N a A Y r
  sound : ∀ Y, N.mem Y F → N.MemberSubset Y ν ∧ ∃ r, ExactWindows_l N a A Y r

include hw marks tail in
/-- 上界。一次自然数超幂已足以把全部消息放进一张内部有限表。
底行可为超幂的任意参数。表的支撑是前 n 个标记所成集合的超积。 -/
theoremₛ hyperfinite_table_l (A : (world M U).Domain)
    (I : kpair_convention_l.Interpretation (world M U)) :
    ∃ F, ExactTable_l (world M U) I (diag M U ω) (fun i => diag M U (h i)) A F ∧
      ∃ T, (∀ n x, M.mem x (T n) ↔ ∃ k, k < n ∧ h k = x) ∧
        (world M U).MemberSubset (point M U T) (point M U h) ∧
        ∀ Y, (world M U).mem Y F ↔ (world M U).MemberSubset Y (diag M U ω) ∧
          ∀ i, (world M U).mem i (diag M U ω) →
            ¬ ((world M U).mem i A ↔ (world M U).mem i Y) → (world M U).mem i (point M U T) := by
  have z := ZFC.models_zf_l (zfc_l Z ultra)
  have w := omega_l Z ultra hw
  have inc := increasing_l ultra marks
  obtain ⟨T,code,sub,read⟩ := mask_l Z ultra hw marks tail (fun _ => True)
  simp only [true_and] at code read
  have fin : Finite_d I (diag M U ω) (point M U T) :=
    ⟨point M U h,(height_l Z hw marks tail).1,ZF.exists_inclusionInjection z I sub⟩
  obtain ⟨F,ff,cover,sound,law⟩ := pool_l z I w fin A inc read
  refine ⟨F,⟨ff,fun r => cover r ?_,sound⟩,T,code,sub,law⟩
  obtain ⟨g,_,subg,v⟩ := mask_l Z ultra hw marks tail r
  exact (can_read_mask_l z w inc _ _).mpr
    ⟨point M U g,fun i m => w.transitive (ZF.modelsKP z) _ (height_l Z hw marks tail).1 _ (subg i m),v⟩

end WindowPower
end YesMetaZFC.SetTheory.Multiverse.SparseTrace
