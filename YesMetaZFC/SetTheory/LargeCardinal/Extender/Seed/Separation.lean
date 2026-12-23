import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalModels

/-! # 临界点单种子的分离判据与尾集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y j d d' P i x A n h α B U ρ σ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include Z oa lx emb crit seed

/-- 单种子上的有界分离。定义域是临界点，像中的检验只在 d 一处进行。 -/
theoremₛ Ed_filter_d.separate_l {n} (φ : Delta0UnarySchema n) (ρ σ : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) j) :
    ∃ A, M.mem A X ∧ (∀ x, M.mem x A ↔ M.mem x d ∧ φ.toUnarySchema.denote ρ x) ∧
      (M.mem A U ↔ φ.toUnarySchema.denote σ d) := by
  haveₛ⟨A,ax,read⟩ := ja_separation_l Z oa lx crit.source φ ρ
    (fun i => emb.inject.1.input_mem_of_pairMember (par i))
  haveₛ⟨B,_,ab⟩ := emb.inject.1.2.2 A ax
  have large := (delta_separates_l I emb.delta φ ρ σ par ab crit.image).mp read
  have sub : M.MemberSubset A d := fun x h => ((read x).mp h).1
  exact ⟨A,ax,read,(ed_filter_member_l I emb.inject.1.1 seed sub ab).trans
    ((large d).trans (and_iff_right (crit.moves_l Z emb)))⟩

theoremₛ Ed_filter_d.tail_l (i : M.Domain) (id' : M.mem i d) :
    ∃ A, M.mem A U ∧ ∀ x, M.mem x A → M.mem i x := by
  let φ : Delta0UnarySchema 1 := {code := closedₛ set! (x i) ⟪i ∈ x⟫,delta0 := deltaₛ .mem ..}
  let ρ : Env M 1 := ⟨fun _ => i,fun _ => i⟩
  have rd x : φ.toUnarySchema.denote ρ x ↔ M.mem i x := readₛ Formula.satisfies_mem_iff ..
  haveₛ⟨A,_,cut,pos⟩ := seed.separate_l Z oa lx emb crit φ ρ ρ (fun _ => crit.fixed _ id')
  exact ⟨A,pos.mpr ((rd d).mpr id'),fun x h => (rd x).mp ((cut _).mp h).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
