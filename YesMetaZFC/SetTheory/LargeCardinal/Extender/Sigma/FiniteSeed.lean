import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageQuery

/-! # 有限坐标集的精确支撑
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f P i x a b r V n z t h H F : M.Domain}
variable {q p v m B J L Q U W G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 有限坐标集由枚举 a 本身的支撑给出。代表把每个投影序列送到它的值域，
所以枚举次序无关，空集也只需零元支撑。 -/
theoremₛ Eu_action_d.finite_seed_l (rl : M.MemberSubset r L)
    (fin : Finite_d I ω V) (vr : M.MemberSubset V r) :
    ∃ m a f q, Co_inj0_d m r a ∧ Rd_entry_d q V J ∧ Rd_triple_d q m a f := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨n,nw,len⟩ := fin
  haveₛ⟨m,a,mw,_,en⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) nw len
  have ar := (co_inj0_iff_l k).mpr ⟨en.1.1.mono_target_l I vr,en.1.2⟩
  have inj := (co_inj0_iff_l k).mpr ⟨(en.1.1.mono_target_l I vr).mono_target_l I rl,en.1.2⟩
  haveₛ⟨_,_,_,lim,lh,ht,dt,_,cut⟩ := uq.source.levels
  haveₛ⟨W,wh,space⟩ := (ja_generated_source_l Z hw lim.1 lh ((ht _).mp dt).1).space m mw
  have wx := ja_value_mono_l K cut.above lh cut.level _ wh
  have tr := ja_value_trans_l K cut.level
  let ran := fun z t : M.Domain => Rd_fun_d .range t t t z
  have test : Rs_def_d uq.source.model (n := 2) (fun v => ran (v 0) (v 1)) :=
    rs_delta_l Z uq.source.model tr envₛ[W] (by rowₛ)
      (rd_graph_m .range (.bound 1) (.bound 1) (.bound 1) (.bound 0))
      (rd_graph_delta_l ..) (by closedₛ) (fun _ => rd_graph_sat_l k ..)
  haveₛ⟨f,ff,gf,read⟩ := uq.source.ready.function_l Z hw cut.ordinal cut.level uq.source.model
    uq.source.amenable wx (Φ := ran) (Ψ := ran) (uq.source.first_l Z test) (by
      intro t tw
      have tx := tr _ wx _ tw
      haveₛ⟨z,zx,val⟩ := uq.source.amenable.1.exists_l k .range tx tx tx
      exact ⟨z,zx,val,fun _ _ => ⟨fun h => rd_fun_unique_l Z.1 h val,fun e => e.symm ▸ val⟩⟩)
  haveₛ⟨q,tag⟩ := pc_triple_exists_l k m a f
  have node : Eg_word_d ω P d L X q := ⟨m,a,f,tag,mw,inj,(uq.source.pool _).mpr gf,W,space,ff⟩
  haveₛ⟨z,_,qz⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr node)
  haveₛ⟨p,pa,seed⟩ := act.seeds mw inj
  let ps : Fin 2 → M.Domain := fun i => [q,p].get i
  have vals : ∀ i, Rd_entry_d (ps i) ([z,a].get i) J := by rowₛ
  have actual : ran z a := (uq.read_l Z vals
    (rd_graph_m .range (.bound 1) (.bound 1) (.bound 1) (.bound 0))
    (rd_graph_delta_l ..) (by closedₛ) (Φ := fun v => ran (v 0) (v 1))
    (fun _ => rd_graph_sat_l k ..)).mpr (uq.measures.all_l Z hw fun e fe v ev => by
      haveₛ⟨t,ct,tv⟩ := (Ew_value_d.read_l tag).mp (ev 0)
      have eq : t = v 1 := cp0_unique_l Z.1 inj.1 fe ct ((seed _ fe _).mp (ev 1))
      exact eq ▸ read _ _ tv)
  have eq : z = V := Z.1.eq_of_same_members _ _ fun x => (actual x).trans
    ⟨fun ⟨_,ix⟩ => en.1.1.output_mem_of_pairMember ix,fun h => by
      haveₛ⟨i,_,ix⟩ := en.2 x h
      exact ⟨i,ix⟩⟩
  exact ⟨m,a,f,q,ar,eq ▸ qz,tag⟩

end YesMetaZFC.SetTheory.LargeCardinal
