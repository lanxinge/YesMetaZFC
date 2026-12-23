import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageRankCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageStrict

/-! # 从阶段历史形成最早的序数标签
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X e f P i x y a A V n z D α η L W G σ K l : M.Domain}

variable (e : Extensional M) in
/-- x 的每个标签都小于 y 的每个标签。 -/
set_predicate Rst_lower_d / rst_lower_m (V f x y) in M using e :=
  ⟪∀ i ∈ V, rd_entry0_sat_l(x,i,f) → ∀ z ∈ V, rd_entry0_sat_l(y,z,f) → i ∈ z⟫

theoremₛ rst_lower_delta_l {n} (V f x y : Term n) : (rst_lower_m V f x y).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))

/-- 允许见证表 W 大于真实理论。只需标签严格尊重源中已出现的先后关系。 -/
structure Rst_ranks_d (l : M.Models KP) (ω X D σ : M.Domain)
    (Φ Ψ : M.Domain → M.Domain → Prop) (W V f : M.Domain) : Prop where
  ordinal : M.IsOrdinal V
  total : Rst_labels_d W V f
  earlier : ∀ x y, M.mem x W → M.mem y W → Rst_before_d l ω X D σ Φ Ψ x y → Rst_lower_d V f x y

variable (e : Extensional M) in
set_predicate Rst_first_d / rst_first_m (L x i) in M using e :=
  ⟪rd_entry0_sat_l(i,x,L) ∧ ∀ z ∈ i, ¬ rd_entry0_sat_l(z,x,L)⟫

theoremₛ rst_first_delta_l {n} (L x i : Term n) : (rst_first_m L x i).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 从层内的一张历史表取每个候选的首次成功阶段。
这里取最小值只用背景模型的基础公理，所取出的图由有界分离形成。 -/
theoremₛ rst_first_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (wx : M.mem W X) (vx : M.mem V X) (ov : M.IsOrdinal V)
    (le : M.mem L X) (hit : ∀ x, M.mem x W → ∃ i, M.mem i V ∧ Rd_entry_d i x L) :
    ∃ f, M.mem f X ∧ Rst_labels_d W V f ∧
      ∀ x i, Rd_entry_d x i f ↔ M.mem x W ∧ M.mem i V ∧ Rst_first_d L x i := by
  haveₛ⟨P,px,prod⟩ := (ja_value_closed_l K oa lx).1.exists_l k .prod wx vx wx
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ set! (z W V L) ⟪∃ x ∈ W, ∃ i ∈ V, ⌜kpair0_m⌝ₚ(z,x,i) ∧ ⌜rst_first_m⌝ₚ(L,x,i)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rst_first_delta_l ..))) }
  let η := envₛ[W,V,L]
  have sat z : φ.toUnarySchema.denote η z ↔
      ∃ x, M.mem x W ∧ ∃ i, M.mem i V ∧ KPair_d M z x i ∧ Rst_first_d L x i := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rst_first_sat_l Z.1]
    rfl
  haveₛ⟨f,fx,sep⟩ := ja_separation_l Z oa lx px φ η (by rowₛ)
  have law x i : Rd_entry_d x i f ↔ M.mem x W ∧ M.mem i V ∧ Rst_first_d L x i := by
    constructor
    · rintro ⟨z,key,zf⟩
      haveₛ⟨_,yw,_,iv,tag,min⟩ := (sat z).mp ((sep z).mp zf).2
      obtain ⟨rfl,rfl⟩ := I.injective key tag
      exact ⟨yw,iv,min⟩
    rintro ⟨xw,iv,min⟩
    haveₛ⟨z,key⟩ := I.total x i
    exact ⟨z,key,(sep z).mpr ⟨(prod z).mpr ⟨x,i,xw,iv,key⟩,(sat z).mpr ⟨x,xw,i,iv,key,min⟩⟩⟩
  refine ⟨f,fx,fun x xw => ?_,law⟩
  obtainₛ G,read := ⟪i ∈ V | rd_entry0_sat_l(i,x,L)⟫
  haveₛ⟨i,iv,ix⟩ := hit _ xw
  haveₛ⟨a,ag,min⟩ := KP.mem_minimal_exists_d k ⟨i,(read i).mpr ⟨iv,ix⟩⟩
  haveₛ⟨av,ax⟩ := (read _).mp ag
  exact ⟨a,av,(law x a).mpr ⟨xw,av,ax,fun z za zx =>
    min z ((read z).mpr ⟨ov.transitive _ av _ za,zx⟩) za⟩⟩

end YesMetaZFC.SetTheory.InnerModel
