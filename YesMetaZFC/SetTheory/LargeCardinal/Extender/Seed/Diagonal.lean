import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.LastCoordinate

/-! # 有限关系的对角交
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R S j d d' P y a b A V n t h H D α β χ : M.Domain}
variable {m E B B' J L Q s T U W ρ R' K : M.Domain}

variable (e : Extensional M) in
private set_predicate Eo_diag_d / eo_diag_m (n S T Q B R a) in M using e :=
  ⟪∀ s ∈ S, Fn0_d(n,a,s) → ∀ t ∈ T, Ra_fs_append_d(n,s,t,a) →
    ∀ y ∈ Q, rd_entry0_sat_l(s,y,B) ↔ rd_entry0_sat_l(t,y,R)⟫

private theoremₛ eo_diag_delta_l {b} (n S T Q B R a : Term b) :
    (eo_diag_m n S T Q B R a).IsDelta0 :=
  .forallMem _ (.imp (fn0_delta_l ..) (.forallMem _ (.imp (ra_fs_append_delta_l ..)
    (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include Z oa lx emb crit seed
variable (hw : M.IsOmega ω) (ly : Ra_level_d A Y) (agree : Ra_agree_d χ X Y)
    (qq : Rd_entry_d Q Q j) (fix : ∀ y, M.mem y Q → Rd_entry_d y y j)
include hw ly agree qq fix

/-- 把在 d 处截出的关系 B 送回像层。任意取值低于 d 的短列及颜色逐点固定，
故 d 满足一次同时量化全部前缀的对角条件。 -/
theoremₛ Ed_filter_d.diagonal_l (nw : M.mem n ω) (mw : M.mem m ω) (rx : M.mem R X) :
    ∃ B H, M.mem B X ∧ M.mem H U ∧ ∀ a, M.mem a H → ∀ s, Fn0_d n a s →
      ∀ t, Fn0_d m d t → Ra_fs_append_d n s t a →
        ∀ y, M.mem y Q → (Rd_entry_d s y B ↔ Rd_entry_d t y R) := by
  haveₛ⟨β,oy,lev⟩ := ly
  have src := ja_generated_source_l Z hw oa lx crit.source
  haveₛ⟨S,V,sx,sp,sv,_⟩ := src.spaces_l Z hw emb crit.image nw
  haveₛ⟨T,W,_,tp,tw,_⟩ := src.spaces_l Z hw emb crit.image mw
  haveₛ⟨R',ry,rr⟩ := emb.inject.1.2.2 _ rx
  have nd := hw.subset_limitOrdinal k (crit.limit_l Z emb) _ nw
  have nn := crit.fixed _ nd
  have ty := ja_value_trans_l K lev
  have dy := ty _ (emb.inject.1.output_mem_of_pairMember crit.image) _ (crit.moves_l Z emb)
  haveₛ⟨B,bx,part⟩ := agree.last_l Z src.closed oy lev sx (emb.inject.1.input_mem_of_pairMember qq)
    (emb.inject.1.output_mem_of_pairMember tw) (ty _ dy _ nd) dy ry
  haveₛ⟨B',_,bb⟩ := emb.inject.1.2.2 _ bx
  have good : Eo_diag_d n V W Q B' R' d := by
    intro s _ fs t wt app y yq
    have ss := (sp s).mpr fs
    have fixed := crit.fixed_seq_l Z emb nd (src.transitive _ sx _ ss) fs
    have eq : Rd_entry_d s y B ↔ Rd_entry_d s y B' := by
      transferₛ via emb.delta using [fixed,fix _ yq,bb,rd_entry0_delta_l] reading rd_entry0_sat_l
    exact eq.symm.trans (part s ss y yq t wt app)
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ set! (a n S T Q B R) ⟪⌜eo_diag_m⌝ₚ(n,S,T,Q,B,R,a)⟫
    delta0 := deltaₛ eo_diag_delta_l .. }
  let ρ (L J D E : M.Domain) := envₛ[n,L,J,Q,D,E]
  have read L J D E a : φ.toUnarySchema.denote (ρ L J D E) a ↔ Eo_diag_d n L J Q D E a :=
    readₛ eo_diag_sat_l Z.1 ..
  haveₛ⟨H,_,cut,hit⟩ := seed.separate_l Z oa lx emb crit φ (ρ S T B R) (ρ V W B' R') (by rowₛ)
  refine ⟨B,H,bx,hit.mpr ((read ..).mpr good),fun a ah s fs t ft st => ?_⟩
  haveₛ⟨ad,h⟩ := (cut _).mp ah
  exact (read ..).mp h s ((sp s).mpr (fs.mono_target_l (crit.ordinal.transitive _ ad))) fs
    t ((tp _).mpr ft) st

end YesMetaZFC.SetTheory.LargeCardinal
