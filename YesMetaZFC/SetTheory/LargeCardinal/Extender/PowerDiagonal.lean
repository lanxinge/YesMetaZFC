import YesMetaZFC.SetTheory.LargeCardinal.Extender.PrincipalPower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight

/-! # 有限幂上的层内对角论证
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X S d f i r A n z h α B Q s T ρ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 只要能把 T 编入 d，就能在本层内构造一个不属于给定族 Q ⊆ T 的测试。
对角集合读取一列的指定坐标，取常值列即可命中给定下标。 -/
theoremₛ ep_diagonal_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (dx : M.mem d X) (zx : M.mem z X) (zn : M.mem z n) (sx : M.mem S X)
    (space : Ep_space_d d n S) (qx : M.mem Q X)
    (sub : M.MemberSubset Q T) (fx : M.mem f X) (inj : M.IsSetInjectionFromTo I f T d) :
    ∃ B, M.mem B X ∧ M.MemberSubset B S ∧ ¬ M.mem B Q := by
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (s d z Q f)
      ⟪∃ B ∈ Q, ∃ i ∈ d, ⌜rd_entry0_m⌝ₚ(B,i,f) ∧ ⌜rd_entry0_m⌝ₚ(z,i,s) ∧ s ∉ B⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))) }
  let ρ := envₛ[d,z,Q,f]
  have read s : φ.toUnarySchema.denote ρ s ↔ ∃ B, M.mem B Q ∧ ∃ i, M.mem i d ∧
      Rd_entry_d B i f ∧ Rd_entry_d z i s ∧ ¬ M.mem s B := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨B,bx,cut⟩ := ja_separation_l Z oa lx sx φ ρ (by rowₛ)
  refine ⟨B,bx,fun s h => ((cut s).mp h).1,fun bq => ?_⟩
  haveₛ⟨i,id',bi⟩ := inj.1.2.2 _ (sub _ bq)
  obtainₛ s,fs,at' := ⟪n ↦ i ∈ d⟫ using I
  have ss := (space _).mpr (fn0_of_function_l k fs)
  have zi := (at' z i).mpr ⟨zn,rfl⟩
  have out (sb : M.mem s B) : False := by
    haveₛ⟨C,_,r,_,cr,zr,no⟩ := (read s).mp ((cut s).mp sb).2
    obtain rfl := fs.1.2 _ _ _ zi zr
    exact no (inj.2 _ _ _ bi cr ▸ sb)
  exact out ((cut _).mpr ⟨ss,(read _).mpr ⟨B,bq,i,id',bi,zi,out⟩⟩)

end YesMetaZFC.SetTheory.LargeCardinal
