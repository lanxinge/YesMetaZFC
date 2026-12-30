import YesMetaZFC.Model.SetTheory.LevyReflection.GaifmanLevels
import YesMetaZFC.SetTheory.KP.Finite
open scoped YesMetaZFC.Tactic.Slim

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

include Z hw in
/-- ZF 通过有限参数的共同秩界和反射层给出共尾初等性所需的局部条件。 -/
theoremₛ ZF.gf_cover_l : Gf_cover_d M := by
  intro Φ n v
  haveₛ⟨T, cover⟩ := kp_finite_cover_l k (List.ofFn v)
  haveₛ⟨_, X, rank, _, tx, low⟩ := ZF.lr_closed_layer_l I Z hw Φ T
  have tr := v_transitive_l I rank
  exact ⟨X,tr,fun i => tr T tx (v i) (cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2,low⟩

namespace Gf_map_d
variable (map : Gf_map_d (M := M) (N := N) r)
include Z hw map

theoremₛ reflect_l {n} (φ : Formula 1 n) (cl : φ.FreeClosed) {X A} (xa : r X A)
    (low : Lr_step_d (lr_queries_l φ cl) X X) (σ : Env N n) (par : ∀ i, N.mem (σ.bound i) A) :
    Formula.satisfies σ φ ↔ Lr_env_d A σ.free φ σ.bound :=
  map.reflect_with_l (ZF.gf_cover_l Z hw) φ cl xa low σ par

/-- 从 ZF 模型出发的隶属共尾 Δ₀ 初等映射保持全部一阶公式。 -/
theoremₛ elementary_l .. (φ cl)
    (ρ : Env M n) (σ) (par : ∀ i, r (ρ.bound i) (σ.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ :=
  map.elementary_with_l (ZF.gf_cover_l Z hw) φ cl ρ σ par

/-- 直接在量词的正文上读写全称断言，使复杂的定义公式保持封装。 -/
theoremₛ universal_l {n} (φ : Formula 1 (n+1)) (cl : φ.FreeClosed)
    (ρ σ par)
    (all : ∀ x, Formula.satisfies (ρ.push x) φ) (y : N.Domain) :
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
