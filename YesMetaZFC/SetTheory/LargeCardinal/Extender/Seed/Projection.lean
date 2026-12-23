import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Comparison
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 支撑序数的单点投影名
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R S j d f g P i x a b n z t h F p v α : M.Domain}
variable {J G ρ K ℓ : M.Domain}

variable (e : Extensional M) in
/-- 在坍塌图 J 中，x 有一个对每份赋值都读取第 i 坐标的名字。 -/
set_predicate Eo_coord_value_d / eo_coord_value_m (d ℓ J i x) in M using e :=
  ⟪∃ p, rd_entry0_sat_l(p,x,J) ∧ ∀ g, Fn0_d(ℓ,d,g) →
    ∀ v, Ew_value_d(d,ℓ,p,g,v) → rd_entry0_sat_l(i,v,g)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z in
theoremₛ Ew_raw_d.project_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : InnerModel.Ja_value_d P α X) (dx : M.mem d X) (src : Ew_source_d k ω d ℓ X F)
    (raw : Ew_raw_d ω d ℓ X X F G R) (col : Wc_map_d G R Y J)
    (diag : Ew_diag_d d ℓ J j) (db : Rd_entry_d d b j) (il : M.mem i ℓ) :
    ∃ x, M.mem x b ∧ Eo_coord_value_d d ℓ J i x := by
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨n,step,nw⟩ := hw.1.2 z zw
  haveₛ⟨a,inj,zi⟩ := eg_single_support_l Z (show Num_d 0 z from zero) step il
  have low := ja_generated_source_l Z hw oa lx dx
  haveₛ⟨S,_,sp⟩ := low.space n nw
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (t v z) ⟪⌜rd_entry0_m⌝ₚ(z,v,t)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ := envₛ[z]
  have read v t : φ.toBinarySchema.denote ρ v t ↔ Rd_entry_d z v t := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨f,fx,fn,select⟩ := low.uniform_l Z nw sp dx φ ρ
    (fun _ => low.closed.naturals_l Z hw dx _ zw)
    (fun t ts => (((sp _).mp ts).2.1 _ step.predecessor_mem).imp fun v h => ⟨h.1,(read v t).mpr h.2⟩)
  haveₛ⟨p,tag⟩ := pc_triple_exists_l k n a f
  have node : Eg_word_d ω X d ℓ X p :=
    ⟨n,a,f,tag,nw,inj,fx,S,sp,fn.mono_target_l (low.transitive _ dx)⟩
  haveₛ⟨x,_,px⟩ := col.function.2.1 p ((raw.node _).mpr node)
  have eval g (fg : Fn0_d ℓ d g) v (pv : Ew_value_d d ℓ p g v) : Rd_entry_d i v g := by
    haveₛ⟨t,ct,tv⟩ := (Ew_value_d.read_l tag).mp pv
    exact (ct.value_l inj.1 fg zi).mp ((read _ _).mp (select _ _ tv))
  exact ⟨x,(raw.test_l Z hw oa lx dx src col diag px db).mpr
    (src.all_l Z hw fun g fg v pv => (fg.bound_l (eval g fg v pv)).2),p,px,eval⟩

end YesMetaZFC.SetTheory.LargeCardinal
