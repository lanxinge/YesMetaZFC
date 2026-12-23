import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowFibers
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageQuery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportInterpretation

/-! # 低支撑名字在临界点像以下的迹
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' f g g' P i x y a b r n z t : M.Domain}
variable {H D F q p u v w B J L Q s U G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 支撑低于 r 的正次数名字，在 j(d) 以下的迹由低层 H 的实际函数给出。
支撑完全不变，从而可以只用长度 r 的扩张子片段解码。 -/
theoremₛ Eu_action_d.low_trace_l (dd : Rd_entry_d d d' j) (rl : M.MemberSubset r L)
    (py : Rd_entry_d p y J) (name : Eg_word_d ω P d r X p) :
    ∃ z, Eg_named_d ω H j d r H z ∧ Ra_cut_d y d' z := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lim,lh,ht,dt,_,cut⟩ := uq.source.levels
  have sub := ja_value_mono_l K cut.above lh cut.level
  have dh := ((ht _).mp dt).1
  haveₛ⟨n,a,f,tag,nw,inj,fp,fn⟩ := name
  have wide := (co_inj0_iff_l k).mpr
    ⟨fn0_function_l k (inj.1.mono_target_l rl),((co_inj0_iff_l k).mp inj).2⟩
  haveₛ⟨D,dH,sp⟩ := (ja_generated_source_l Z hw lim.1 lh dh).space n nw
  haveₛ⟨g,gh,fg,keep⟩ := uq.source.low_fibers_l Z dH dh fp (fn.at_l Z.1 sp)
  haveₛ⟨g',_,gg⟩ := act.elementary.inject.1.2.2 _ (sub _ gh)
  haveₛ⟨q,key⟩ := pc_triple_exists_l k n a g
  have node : Eg_word_d ω P d L X q := ⟨n,a,g,key,nw,wide,
    uq.source.internal_l Z _ (sub _ gh),D,sp,fg.mono_target_l sub⟩
  haveₛ⟨z,_,qz⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr node)
  haveₛ⟨s,sa,seed⟩ := act.seeds nw wide
  haveₛ⟨v,vg,cg⟩ := act.diagonal gg
  haveₛ⟨w,wd,cd⟩ := act.diagonal dd
  let ns : Fin 5 → M.Domain := fun i => [s,q,v,p,w].get i
  let ys : Fin 5 → M.Domain := fun i => [a,z,g',y,d'].get i
  have vals : ∀ i, Rd_entry_d (ns i) (ys i) J := by rowₛ
  have read := uq.read_l Z vals (set! (a z g y d) ⟪⌜rd_entry0_m⌝ₚ(a,z,g) ∧ ⌜ra_cut_m⌝ₚ(y,d,z)⟫)
    (.conj (rd_entry0_delta_l ..) (ra_cut_delta_l ..)) (by closedₛ)
    (Φ := fun u => Rd_entry_d (u 0) (u 1) (u 2) ∧ Ra_cut_d (u 3) (u 4) (u 1))
    (fun _ => (Formula.satisfies_conj_iff ..).trans (and_congr (rd_entry0_sat_l Z.1 ..) (ra_cut_sat_l ..)))
  have node' {t x} (tx : Rd_entry_d t x J) := (uq.raw.node _).mp (uq.collapse.function.bound_l tx).1
  haveₛ⟨az,trace⟩ := read.mpr (uq.measures.all_l Z hw fun e fe u ev => by
    have eqg : u 2 = g := (node' vg).unique_l k fe (ev 2) (cg e fe)
    have eqd : u 4 = d := (node' wd).unique_l k fe (ev 4) (cd e fe)
    have ct := (seed _ fe _).mp (ev 0)
    haveₛ⟨t,ct',ty⟩ := (Ew_value_d.read_l tag).mp (ev 3)
    haveₛ⟨i,ci,iz⟩ := (Ew_value_d.read_l key).mp (ev 1)
    have uz : Rd_entry_d (u 0) (u 1) g := cp0_unique_l Z.1 wide.1 fe ci ct ▸ iz
    have uy : Rd_entry_d (u 0) (u 3) f := cp0_unique_l Z.1 wide.1 fe ct' ct ▸ ty
    exact ⟨eqg.symm ▸ uz,eqd.symm ▸ ra_cut_iff_l.mpr (keep _ _ _ uy uz)⟩)
  exact ⟨z,⟨n,a,g,⟨nw,inj,gh,D,sp,fg⟩,g',gg,az⟩,trace⟩

end YesMetaZFC.SetTheory.LargeCardinal
