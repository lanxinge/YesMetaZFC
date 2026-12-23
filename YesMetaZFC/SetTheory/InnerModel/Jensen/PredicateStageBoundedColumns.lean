import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageIndex

/-! # 用临界点以下的列代替所有成功阶段
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X S d f g i x y r δ A z t D α L W A' ρ K : M.Domain}

/-- d 列与全部阶段交替共尾。第一项允许一列覆盖许多早期阶段，
第二项保证同一列的所有元素都在某个共同阶段已成功。 -/
def Rst_columns_d (ρ d S : M.Domain) (Φ : M.Domain → M.Domain → Prop) : Prop :=
  (∀ δ, M.mem δ ρ → ∃ i, M.mem i d ∧ ∀ x, Φ δ x → Rd_entry_d x i S) ∧
  (∀ i, M.mem i d → ∃ δ, M.mem δ ρ ∧ ∀ x, Rd_entry_d x i S → Φ δ x)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 多余条目给出两种无界性。用前者越过每个固定阶段，用后者越过
每个真条目。反过来，同一编号只对应一个共尾值，故整列有共同界。 -/
theoremₛ rst_columns_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ord : M.IsOrdinal ρ)
    (ne : M.mem ω ρ) (wx : M.mem W X) (dx : M.mem d X) (inX : M.mem D X)
    (fx : M.mem f X) (fn : Fn0_d D X f) (gx : M.mem g X) (inj : M.IsSetInjectionFromTo I g D d)
    (le : M.mem L X) {Φ Ψ : M.Domain → M.Domain → Prop}
    (all : ∀ x, M.mem x W ↔ ∃ δ, M.mem δ ρ ∧ Rst_seen_d k ω X A' ρ Φ Ψ δ x)
    (unbounded : ∀ δ, M.mem δ ρ → ∃ x, M.mem x W ∧ ¬ Rst_seen_d k ω X A' ρ Φ Ψ δ x)
    (cofinal : ∀ x, M.mem x W → ∃ t, M.mem t D ∧ ∃ y, M.mem y W ∧ Rd_entry_d t y f ∧
      Rst_before_d k ω X A' ρ Φ Ψ x y)
    (before : ∀ x y, M.mem x W → M.mem y W →
      (Rd_entry_d x y L ↔ Rst_before_d k ω X A' ρ Φ Ψ x y)) :
    ∃ S, M.mem S X ∧ Rst_columns_d ρ d S (Rst_seen_d k ω X A' ρ Φ Ψ) := by
  haveₛ⟨S,sx,read⟩ := rst_index_l Z oa lx wx dx inX fx gx le
  refine ⟨S,sx,?_,?_⟩
  · intro δ dr
    haveₛ⟨z,zw,late⟩ := unbounded δ dr
    haveₛ⟨t,td,y,yw,ty,lt⟩ := cofinal z zw
    haveₛ⟨i,id',ti⟩ := inj.1.2.2 t td
    have no : ¬ Rst_seen_d k ω X A' ρ Φ Ψ δ y := by
      intro hit
      haveₛ⟨r,rd,yes⟩ := lt.down_l Z ord dr hit
      exact late (yes.mono_l ((ord.mem dr).transitive _ rd))
    refine ⟨i,id',fun x seen => ?_⟩
    have xw := (all _).mpr ⟨δ,dr,seen⟩
    exact (read x i).mpr ⟨xw,id',t,td,ti,y,yw,ty,(before _ _ xw yw).mpr ⟨δ,dr,seen,no⟩⟩
  intro i _
  by_cases used : ∃ x, Rd_entry_d x i S
  case neg => exact ⟨ω,ne,fun x xi => (used ⟨x,xi⟩).elim⟩
  haveₛ⟨x,xi⟩ := used
  haveₛ⟨_,_,t,_,ti,y,yw,ty,_⟩ := (read _ _).mp xi
  haveₛ⟨δ,dr,yes⟩ := (all y).mp yw
  refine ⟨δ,dr,fun z zi => ?_⟩
  haveₛ⟨zw,_,_,_,ui,_,_,uy,rel⟩ := (read _ _).mp zi
  obtain rfl := inj.2 _ _ _ ti ui
  obtain rfl := (fn0_function_l k fn).1.2 _ _ _ ty uy
  haveₛ⟨r,rd,hit⟩ := ((before _ _ zw yw).mp rel).down_l Z ord dr yes
  exact hit.mono_l ((ord.mem dr).transitive _ rd)

end YesMetaZFC.SetTheory.InnerModel
