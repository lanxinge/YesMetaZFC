import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageStrict

/-! # 把共尾列的先后关系改按小序数编号
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X S d f g P i x y A z t D α η L W K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- f 的值按先后关系 L 共尾，g 把输入域单射到 d。
给 x 记下所有能超过它的输入编号，而不必对编号逐个取最小值。 -/
theoremₛ rst_index_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (wx : M.mem W X) (dx : M.mem d X) (inX : M.mem D X)
    (fx : M.mem f X) (gx : M.mem g X) (le : M.mem L X) :
    ∃ S, M.mem S X ∧ ∀ x i, Rd_entry_d x i S ↔ M.mem x W ∧ M.mem i d ∧
      ∃ t, M.mem t D ∧ Rd_entry_d t i g ∧ ∃ y, M.mem y W ∧ Rd_entry_d t y f ∧ Rd_entry_d x y L := by
  haveₛ⟨P,px,prod⟩ := (ja_value_closed_l K oa lx).1.exists_l k .prod wx dx wx
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (z W d D g f L) ⟪∃ x ∈ W, ∃ i ∈ d, ⌜kpair0_m⌝ₚ(z,x,i) ∧
      ∃ t ∈ D, ⌜rd_entry0_m⌝ₚ(t,i,g) ∧ ∃ y ∈ W, ⌜rd_entry0_m⌝ₚ(t,y,f) ∧ ⌜rd_entry0_m⌝ₚ(x,y,L)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))) }
  let η := envₛ[W,d,D,g,f,L]
  have sat z : φ.toUnarySchema.denote η z ↔
      ∃ x, M.mem x W ∧ ∃ i, M.mem i d ∧ KPair_d M z x i ∧
        ∃ t, M.mem t D ∧ Rd_entry_d t i g ∧ ∃ y, M.mem y W ∧ Rd_entry_d t y f ∧ Rd_entry_d x y L := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨S,sx,read⟩ := ja_separation_l Z oa lx px φ η (by rowₛ)
  refine ⟨S,sx,fun x i => ⟨?_,?_⟩⟩
  · rintro ⟨z,key,zs⟩
    haveₛ⟨_,xw,_,id',tag,yes⟩ := (sat z).mp ((read z).mp zs).2
    obtain ⟨rfl,rfl⟩ := I.injective key tag
    exact ⟨xw,id',yes⟩
  rintro ⟨xw,id',yes⟩
  haveₛ⟨z,key⟩ := I.total x i
  exact ⟨z,key,(read z).mpr ⟨(prod z).mpr ⟨x,i,xw,id',key⟩,
    (sat z).mpr ⟨x,xw,i,id',key,yes⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
