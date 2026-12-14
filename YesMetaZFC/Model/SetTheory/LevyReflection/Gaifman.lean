import YesMetaZFC.Model.SetTheory.LevyReflection.GaifmanTransfer
import YesMetaZFC.SetTheory.KP.Finite

/-! # Gaifman 共尾初等性定理

将给定参数所在层扩大到容纳目标中的见证。在扩大的层内使用归纳假设，
再把有界真值送回最初的反射层。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {r : M.Domain → N.Domain → Prop}
  (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private theoremₛ gf_push_l {n} (σ : Env N n) (y : N.Domain) :
    (σ.push y).bound = Fin.cases y σ.bound := funext (Fin.cases rfl (fun _ => rfl))

namespace Gf_map_d
variable (map : Gf_map_d (M := M) (N := N) r)
include Z hw map

private theoremₛ larger_l {X A} (xa : r X A) (Φ : Lr_family) (y) :
    ∃ Y B, r Y B ∧ M.MemberSubset X Y ∧ N.MemberSubset A B ∧ N.mem y B ∧ Lr_step_d Φ Y Y := by
  obtain_dep ⟨T, U, tu, yu⟩ := map.cofinal y
  obtainₛ D, pair := ⟪{X, T}⟫
  obtain_dep ⟨a, Y, vy, _, dy, step⟩ := ZF.lr_closed_layer_l I Z hw Φ D
  obtain_dep ⟨B, yb⟩ := map.total Y
  have ty := v_transitive_l I vy
  have sub := ty X (ty D dy X ((pair X).mpr (.inl rfl)))
  have tb := ty T (ty D dy T ((pair T).mpr (.inr rfl)))
  exact ⟨Y, B, yb, sub, (map.subset_l xa yb).mp sub,
    (map.subset_l tu yb).mp tb y yu, step⟩

theoremₛ reflect_l .. (φ : Formula 1 n) (cl : φ.FreeClosed) {X A} (xa)
    (low : Lr_step_d (lr_queries_l φ cl) X X) (σ) (par : ∀ i, N.mem (σ.bound i) A) :
    Formula.satisfies σ φ ↔ Lr_env_d A σ.free φ σ.bound := by
  revert cl
  induction φ generalizing X A with
  | falsum | truth => intros; exact Iff.rfl
  | mem s t => intros; exact Iff.rfl
  | atom r hr ts => intros; exact Iff.rfl
  | neg φ ih =>
    intro cl low
    rw [Formula.satisfies_neg_iff, Lr_env_d]
    exact not_congr (ih xa σ par cl low)
  | conj φ ψ ih ih' | disj φ ψ ih ih' | imp φ ψ ih ih' | iff φ ψ ih ih' =>
    intro cl low
    simp only [Definitional.Formula.FreeClosed] at cl
    have left := ih xa σ par cl.1 (fun q hq => low q (List.mem_append_left _ hq))
    have right := ih' xa σ par cl.2 (fun q hq => low q (List.mem_append_right _ hq))
    simp only [Lr_env_d, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, left, right]
  | existsE φ ih =>
    intro cl low
    rw [Formula.satisfies_exists_iff, Lr_env_d]
    constructor
    · rintro ⟨y, hy⟩
      obtain_dep ⟨Y, B, yb, sub, ab, by', high⟩ := map.larger_l Z hw xa (lr_queries_l (.existsE φ) cl) y
      have both := map.pair_l (.existsE φ) cl xa yb sub low high σ par
      rw [Lr_env_d, Lr_env_d] at both
      have step := ih yb (σ.push y) (Fin.cases by' (fun i => ab _ (par i))) cl
        (fun q hq => high q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact both.mpr ⟨y, by', step.mp hy⟩
    · rintro ⟨y, ya, hy⟩
      have step := ih xa (σ.push y) (Fin.cases ya par) cl (fun q hq => low q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact ⟨y, step.mpr hy⟩
  | forallE φ ih =>
    intro cl low
    rw [Formula.satisfies_forall_iff, Lr_env_d]
    constructor
    · intro all y ya
      have step := ih xa (σ.push y) (Fin.cases ya par) cl (fun q hq => low q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact step.mp (all y)
    · intro all y
      obtain_dep ⟨Y, B, yb, sub, ab, by', high⟩ := map.larger_l Z hw xa (lr_queries_l (.forallE φ) cl) y
      have both := map.pair_l (.forallE φ) cl xa yb sub low high σ par
      rw [Lr_env_d, Lr_env_d] at both
      have step := ih yb (σ.push y) (Fin.cases by' (fun i => ab _ (par i))) cl
        (fun q hq => high q (List.mem_cons_of_mem _ hq))
      rw [gf_push_l] at step
      exact step.mpr (both.mp all y by')

/-- 从 ZF 模型出发的隶属共尾 Δ₀ 初等映射保持全部一阶公式。 -/
theoremₛ elementary_l .. (φ cl)
    (ρ : Env M n) (σ) (par : ∀ i, r (ρ.bound i) (σ.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  obtain_dep ⟨T, cover⟩ := kp_finite_cover_l k (List.ofFn ρ.bound)
  obtain_dep ⟨a, X, rank, _, tx, low⟩ := ZF.lr_closed_layer_l I Z hw (lr_queries_l φ cl) T
  obtain_dep ⟨A, xa⟩ := map.total X
  have inside i := v_transitive_l I rank T tx (ρ.bound i) (cover _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).2
  let w : Fin n → Term (n+1) := fun i => .bound i.succ
  have left := lr_reflect_core_l φ cl low ρ (ρ.push X) .newest w rfl (fun _ => rfl) inside
  have eq := map.delta (φ := lr_rel_m φ .newest w) (lr_rel_delta_l ..)
    (lr_rel_closed_l φ cl .newest w rfl (fun _ => rfl)) (ρ.push X) (σ.push A) (Fin.cases xa par)
  have right := map.reflect_l Z hw φ cl xa low σ (fun i => (map.member_l (par i) xa).mp (inside i))
  exact left.trans (eq.trans ((lr_rel_open_sat_l φ (σ.push A) w .newest).trans right.symm))

/-- 直接在量词的正文上读写全称断言，使复杂的定义公式保持封装。 -/
theoremₛ universal_l {n} (φ : Formula 1 (n+1)) (cl : φ.FreeClosed)
    (ρ σ par)
    (all : ∀ x, Formula.satisfies (ρ.push x) φ) (y) :
    Formula.satisfies (σ.push y) φ := by
  have step := map.elementary_l Z hw (.forallE φ) cl ρ σ par
  exact (Formula.satisfies_forall_iff ..).mp (step.mp ((Formula.satisfies_forall_iff ..).mpr all)) y

theoremₛ models_l {T} (ext : Extensional N) (h : M.Models T) : N.Models T := by
  refine ⟨ext, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro v
  obtain ⟨a⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => a⟩
  exact (map.elementary_l Z hw s.formula s.freeClosed ρ ⟨Fin.elim0, v⟩ (fun i => i.elim0)).mp
    ((Structure.satisfiesSentence_iff M s).mp (h.2 s hs) ρ.free)

end Gf_map_d

end YesMetaZFC.SetTheory
