import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Coordinates

/-! # 单种子正集在长支撑上的柱集
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j d d' P i x a A n z D F α B B' L s T : M.Domain}
variable {U A' ρ K : M.Domain}

variable (e : Extensional M) in
private set_predicate Eo_coord_d / eo_coord_m (z B s) in M using e :=
  ⟪∃ x ∈ B, rd_entry0_sat_l(z,x,s)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include Z oa lx emb crit seed
variable (hw : M.IsOmega ω) (trace : Eg_trace_d ω d L X j F)
    (sub : M.MemberSubset L d') (nw : M.mem n ω) (inj : Co_inj0_d n L a)
include hw trace sub nw inj

/-- 在支撑 a 的 z 位放 d。将单种子的任一正集 B 提升为该支撑上的
柱集，正性由像中的 a 直接见证。 -/
theoremₛ Ed_filter_d.cylinder_l (zd : M.mem z d) (hit : Rd_entry_d z d a)
    (bu : M.mem B U) :
    ∃ A, M.mem A X ∧ Eg_arity_d d n A ∧ Eg_hit_d F a A ∧
      ∀ s, M.mem s A → ∃ x, M.mem x B ∧ Rd_entry_d z x s := by
  haveₛ⟨_,B',bb,db⟩ := (seed _).mp bu
  have src := ja_generated_source_l Z hw oa lx crit.source
  haveₛ⟨S,T,sx,space,st,new⟩ := src.spaces_l Z hw emb crit.image nw
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (s z B) ⟪⌜eo_coord_m⌝ₚ(z,B,s)⟫
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ (D : M.Domain) := envₛ[z,D]
  have read D s : φ.toUnarySchema.denote (ρ D) s ↔ Eo_coord_d z D s := readₛ eo_coord_sat_l Z.1 ..
  have zz := crit.fixed _ zd
  have par : ∀ i, Rd_entry_d ((ρ B).bound i) ((ρ B').bound i) j := by rowₛ
  haveₛ⟨A,ax,cut⟩ := ja_separation_l Z oa lx sx φ (ρ B)
    (fun i => emb.inject.1.input_mem_of_pairMember (par i))
  haveₛ⟨A',_,aa⟩ := emb.inject.1.2.2 A ax
  have dst := (delta_separates_l I emb.delta φ _ _ par aa st).mp cut
  have ar : Eg_arity_d d n A := fun s sa => (space s).mp ((cut s).mp sa).1
  have pos := (dst a).mpr ⟨(new a).mpr (inj.1.mono_target_l sub),(read _ _).mpr ⟨d,db,hit⟩⟩
  exact ⟨A,ax,ar,(trace _ nw a inj _ ax).mpr ⟨ar,A',aa,pos⟩,fun s sa =>
    (read _ _).mp ((cut s).mp sa).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
