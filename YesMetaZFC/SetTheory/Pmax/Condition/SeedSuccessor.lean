import YesMetaZFC.SetTheory.Pmax.Condition.SeedCoordinate
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorLos
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! # 给定正集种子的实际单模型后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 传递行使用原 κ 作坐标，真实子集迹和函数代表逐点一致。 -/
theorem co_raw_archive_l {ω κ D c R P U o F π B S j : M.Domain}
    (tr : M.TransitiveSet D) (src : Smem_d I c D R) (κD : M.mem κ D)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (th : Sc_theory_d I ω D R) (power : FilterZF.Source_d D κ P)
    (ultra : FilterZF.Rel_ultra_d (ℳ := M) κ P U) (ult : Il_ult_d Z ω κ D c R U o F π B S j) :
    ∃ t, Il_rel_ultra_d I ω c D R κ U κ t P U o F π B S j := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  have ext : Extensional L := smem_ext_l I src.1 src.2 tr Z.1
  obtain ⟨t,ft₀,read⟩ := fn0_identity_l kp κ
  have ft := ft₀.mono_target_l (tr κ κD)
  have trace {C A : M.Domain} (cD : M.mem C D) :
      Rt_trace_d I κ t R C A ↔ ∀ x, M.mem x A ↔ M.mem x κ ∧ M.mem x C := by
    refine forall_congr' fun x => iff_congr Iff.rfl ?_
    exact and_congr_right fun xκ => ⟨fun ⟨y,xy,yc⟩ =>
      ((read x y).mp xy).2.symm ▸ ((src.2 y C).mp yc).2.2,
      fun xc => ⟨x,(read x x).mpr ⟨xκ,rfl⟩,(src.2 x C).mpr ⟨tr κ κD x xκ,cD,xc⟩⟩⟩
  have sources : Rt_source_d I D R κ t P := by
    intro A
    constructor
    · intro h
      obtain ⟨aD,sub⟩ := (power A).mp h
      exact ⟨A,aD,(trace aD).mpr fun x => ⟨fun xa => ⟨sub x xa,xa⟩,And.right⟩⟩
    · rintro ⟨C,cD,tab⟩
      have arb := (trace cD).mp tab
      let φ : Delta0UnarySchema 1 := {body := .mem .newest (.bound 1),delta0 := .mem _ _}
      let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
      obtain ⟨E,eD,inter⟩ := il_delta_separate_l Z src tr kD φ ρ (fun _ => cD) κD
      have cut x : M.mem x E ↔ M.mem x κ ∧ M.mem x C :=
        (inter x).trans (and_congr_right fun _ => Formula.satisfies_mem_iff ..)
      have eq := Z.1.eq_of_same_members E A (fun x => (cut x).trans (arb x).symm)
      exact eq ▸ (power E).mpr ⟨eD,fun x hx => ((cut x).mp hx).1⟩
  have fibers : ∀ A, M.mem A U ↔ ∃ C, M.mem C U ∧ Rt_trace_d I κ t R C A := by
    intro A
    constructor
    · intro au
      have ⟨aD,sub⟩ := (power A).mp (ultra.admissible A au)
      exact ⟨A,au,(trace aD).mpr fun x => ⟨fun xa => ⟨sub x xa,xa⟩,And.right⟩⟩
    · rintro ⟨C,cu,tab⟩
      obtain ⟨cD,sub⟩ := (power C).mp (ultra.admissible C cu)
      have arb := (trace cD).mp tab
      exact (Z.1.eq_of_same_members C A (fun x =>
        ⟨fun xc => (arb x).mpr ⟨sub x xc,xc⟩,fun xa => ((arb x).mp xa).2⟩)) ▸ cu
  have graph {f : M.Domain} (fD : M.mem f D) (ff : Fn0_d κ D f) : Rc_graph_d I D R t f f := by
    refine (rc_graph_native_l I src.1.2.1 ext ft ff ⟨f,fD⟩).mpr fun s x y sx => ?_
    have eq : s = x.val := ((read s x.val).mp sx).2
    subst s
    exact (image_entry_iff_l (Subtype.val : L.Domain → M.Domain) (fun _ _ h => Subtype.ext h)
      (smem_full_l I src tr) (KP.exists_pair kD) Z.1 x y ⟨f,fD⟩).symm
  have family : Rc_family_d I D R κ κ t F := by
    intro g
    constructor
    · intro gF
      obtain ⟨gD,gg⟩ := (ult.representatives g).mp gF
      have sf := sc_function_domain_l (th.algebra_l I kp tr src) gD gg
      exact ⟨gg,g,(rf_fun_mem_l I Z.1 tr src κD).mpr sf,graph gD gg⟩
    · rintro ⟨gg,f,rf,fgg⟩
      obtain ⟨fD,C,cD,ff⟩ := (rf_fun_mem_l I Z.1 tr src κD).mp rf
      have fv := ff.mono_target_l (tr C cD)
      have eq := Rc_graph_d.unique_l I Z.1 ft gg fv fgg (graph fD fv)
      exact (ult.representatives g).mpr ⟨eq.symm ▸ fD,gg⟩
  exact ⟨t,ft,fun s x sx => by
      obtain ⟨sκ,rfl⟩ := (read s x).mp sx
      exact (src.2 s κ).mpr ⟨tr κ κD s sκ,κD,sκ⟩,
    fun x h => ⟨x,(read x x).mpr ⟨((src.2 x κ).mp h).2.2,rfl⟩⟩,
    sources,ultra,fibers,family,ult.model,ult.elementary,ult.rows⟩

/-- 种子给出真正的原后继证书，并在应用可迭代性之前交付可数商和恒等类。 -/
theorem co_seed_raw_successor_l {ω κ D c R P J p : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (lim : M.IsLimitOrdinal κ) (bound : Id_bounded_d κ J)
    (th : Sc_theory_d I ω D R) (unif : Sc_uniform_d I ω D R κ)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (pp : M.mem p P) (pj : ¬ M.mem p J) :
    ∃ q U t o F π B S j d, M.mem p U ∧ M.CardinalLessOrEqual I B ω ∧ Il_pos_generic_d D R κ J q U ∧
      Il_rel_ultra_d I ω c D R κ U κ t P U o F π B S j ∧
      Il_succ_d I ω c D R κ J U o B S j ∧ Co_id_class_d κ P U j S d := by
  obtain ⟨Q,U,pu,raw,ultra,norm,null⟩ :=
    co_seed_ideal_l Z hw dc tr src kD count κD pD jD power ideal normal pp pj
  obtain ⟨f,fD,ff,_⟩ := il_const_member_l Z src tr kD κD κD κD
  obtain ⟨F,o,π,B,S,rep,model⟩ := rp_family_model_l I Z ultra.base fD ff R
  obtain ⟨j,map,rows⟩ := rs_constant_embedding_l Z hw tr src th unif κD power ultra rep model
  have los : Il_los_d Z ω κ D c R U o π B :=
    fun _ _ _ _ _ hc space ha he ha' hz =>
      rs_satisfies_l Z hw tr src th unif κD power ultra rep model space hc ha he ha' hz
  let ult : Il_ult_d Z ω κ D c R U o F π B S j := ⟨rep,model,map,rows,los⟩
  obtain ⟨t,archive⟩ := co_raw_archive_l Z tr src κD kD th power ultra ult
  obtain ⟨d,_,coord⟩ := co_ult_id_class_l Z hw tr src kD κD th lim power ultra norm null bound archive
  obtain ⟨ι,ident,read⟩ := smap_identity_l I Z (X := B) (c := o) hw
  have bij : M.IsSetBijectionFromTo I ι B B := ⟨ident.1,fun x hx => ⟨x,hx,(read x x).mpr ⟨hx,rfl⟩⟩⟩
  have comp : It_comp_d j ι j := ⟨map.1.1.1.1,fun x y => ⟨
    fun xy => ⟨y,xy,(read y y).mpr ⟨map.1.1.output_mem_of_pairMember xy,rfl⟩⟩,
    fun ⟨z,xz,zy⟩ => ((read z y).mp zy).2 ▸ xz⟩⟩
  obtain ⟨g₀,gD⟩ := count
  obtain ⟨inc,iF⟩ := ZF.exists_inclusionInjection Z I (fun v h => ((rep v).mp h).1)
  obtain ⟨e,eF⟩ := ZF.exists_compositionInjection Z I iF gD
  obtain ⟨a,ef,ret⟩ := ZF.injection_retract_l I Z eF (fun _ h => h) ((rep f).mpr ⟨fD,ff⟩)
  obtain ⟨v,vf,vread⟩ := ZF.exists_compositionFunction Z I ef model.map.projection
  have onto : M.IsSetSurjectiveOnto I v ω B := by
    intro b bB
    obtain ⟨r,rb⟩ := (model.map.range b).mp bB
    obtain ⟨i,iw,ri⟩ := eF.1.2.2 r (model.map.projection.input_mem_of_pairMember rb)
    exact ⟨i,iw,(vread i b).mpr ⟨iw,r,ret r i ri,rb⟩⟩
  obtain ⟨w,inj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (hw.isOrdinal kp) vf onto
  exact ⟨Q,U,t,o,F,π,B,S,j,d,pu,⟨w,inj⟩,raw,archive,
    ⟨Q,κ,t,P,U,o,F,π,B,S,j,ι,raw,archive,model.code,bij,ident,comp⟩,coord⟩

end YesMetaZFC.SetTheory.Pmax
