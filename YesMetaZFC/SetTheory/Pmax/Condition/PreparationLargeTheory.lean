import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargePower
import YesMetaZFC.SetTheory.Pmax.Hull.Sigma1Replacement

/-! # 实际准备后大壳的 KP、全分离、幂集和 Σ₁ 替换 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u

noncomputable abbrev co_large_power_s : Sentence := ⟨sc_power_m,
  by simp -implicitDefEqProofs [sc_power_m,Definitional.Formula.FreeClosed]⟩

/-- 由实际迫后背景重新验证各项理论。替换先取遗传小的收集界，再取精确像集。 -/
theorem co_large_native_theory_l (E : Structure.{u}) (CE : E.Models ZFC) {w θ Y : E.Domain}
    (hw : E.IsOmega w) (wθ : E.mem w θ) (lim : E.IsLimitOrdinal θ)
    (strong : E.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ)
    (layer : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) θ Y)
    (ny : Nonempty {x : E.Domain // E.mem x Y}) :
    let L := rt_model_l Y ny
    L.Models KP ∧ Mh_sigma1_replacement_d L ∧ Sep_schema_d L ∧ L.SatisfiesSentence co_large_power_s := by
  let Z := ZFC.models_zf_l CE
  let I := kp_pair_l (ZF.modelsKP Z)
  let L := rt_model_l Y ny
  obtain_dep ⟨c,R,p⟩ := smdl_membership_l I Z (ny.elim fun a => ⟨a.val,a.property⟩)
  let S := smdl_structure_l I (R := R) p.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have read (s : Sentence) (h : S.SatisfiesSentence s) : L.SatisfiesSentence s :=
    (Structure.satisfiesSentence_iff L s).mpr fun f => (smem_formula_l I p ny s.formula ⟨Fin.elim0,f⟩).mpr
      ((Structure.satisfiesSentence_iff S s).mp h f)
  have kp := mh_h_kp_l CE hw lim wθ layer p
  have rep : Mh_sigma1_replacement_d S := mh_h_sigma1_replacement_l CE hw lim wθ layer p
  refine ⟨⟨rt_model_ext_l Z.1 tr ny,fun s hs => read s (kp.2 s hs)⟩,fun φ hφ => read _ (rep φ hφ),?_,?_⟩
  · intro n φ η A
    obtain_dep ⟨D,hD⟩ := mh_h_separation_l CE lim layer p φ ⟨η.bound,η.free⟩ A
    refine ⟨D,fun x => ?_⟩
    have sat : φ.denote η x ↔ φ.denote (⟨η.bound,η.free⟩ : Env S n) x :=
      (UnarySchema.denote_iff φ η x).trans
        ((smem_formula_l I p ny φ.code.erase (η.push x)).trans
          (UnarySchema.denote_iff φ (⟨η.bound,η.free⟩ : Env S n) x).symm)
    exact (smem_member_l I p.1 p.2 x D).symm.trans
      ((hD x).trans (and_congr (smem_member_l I p.1 p.2 x A) sat.symm))
  · refine (Structure.satisfiesSentence_iff L co_large_power_s).mpr fun f => (sc_power_sat_l tr ny ⟨Fin.elim0,f⟩).mpr ?_
    intro A aY
    obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z A
    have pY := mh_power_hmem_l Z lim strong layer aY pow
    exact ⟨P,pY,fun x => ⟨fun h => ⟨tr P pY x h,(pow x).mp h⟩,fun h => (pow x).mpr h.2⟩⟩

variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原大壳中取得幂集公理的力迫句，参数只沿已登记的实际偏序。 -/
theorem co_large_slice_power_force_l {ω μ σ θ H c S : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ)
    (layer : H_d I θ H) (src : Smem_d I c H S)
    {Q R z b : (smdl_structure_l I (R := S) src.1.2.1).Domain}
    (O : Cond_order_d M Q.val R.val z.val) (bQ : M.mem b.val Q.val) (bz : b.val ≠ z.val)
    (size : M.CardinalLessOrEqual I Q.val μ) : Forces_d _ Q R z sc_power_m ⟨Fin.elim0,fun _ => Q⟩ b :=
  co_large_slice_sentence_force_l CM hw wσ μσ strong cf layer src O bQ bz size co_large_power_s
    (fun E CE _ _ _ hw wθ lim strong layer ny => (co_large_native_theory_l E CE hw wθ lim strong layer ny).2.2.2)

/-- 大壳的同一个实际泛型同时验证 KP、所有原生分离和 Σ₁ 替换实例，以及幂集。 -/
theorem co_large_slice_theory_collapse_l {ω μ σ θ H c S N d T j : M.Domain}
    (hw : M.IsOmega ω) (wσ : M.mem ω σ) (μσ : M.mem μ σ)
    (strong : M.IsStrongLimitCardinal I θ) (cf : M.IsCofinality I σ θ) (layer : H_d I θ H)
    (src : Smem_d I d N T) (dst : Smem_d I c H S) (map : Smap_d I ω d c N H j)
    {Q R z b : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    {Q' R' z' b' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (qj : Rd_entry_d Q.val Q'.val j) (rj : Rd_entry_d R.val R'.val j)
    (zj : Rd_entry_d z.val z'.val j) (bj : Rd_entry_d b.val b'.val j)
    (O' : Cond_order_d M Q'.val R'.val z'.val) (bQ : M.mem b'.val Q'.val) (bz : b'.val ≠ z'.val)
    (size : M.CardinalLessOrEqual I Q'.val μ)
    (kp : (smdl_structure_l I (R := T) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := T) src.1.2.1))
    (wf : _root_.WellFounded (smdl_structure_l I (R := T) src.1.2.1).mem)
    (O : Cond_order_d (smdl_structure_l I (R := T) src.1.2.1) Q R z)
    {G : (smdl_structure_l I (R := T) src.1.2.1).Domain → Prop}
    (g : Generic_d (smdl_structure_l I (R := T) src.1.2.1) Q R z G) (bg : G b) :
    let E := ext_structure_l (il_weak_names_l kp wf Q) G
    E.Models KP ∧ Mh_sigma1_replacement_d E ∧ Sep_schema_d E ∧ (∀ A, ∃ P, E.IsPowerSetOf P A) := by
  let E := ext_structure_l (il_weak_names_l kp wf Q) G
  have send := co_large_slice_sentence_collapse_l CM hw wσ μσ strong cf layer src dst map qj rj zj bj
    O' bQ bz size kp sep wf O g bg
  refine ⟨⟨ext_extensional_l (il_weak_names_l kp wf Q) G,fun s hs => send s ?_⟩,
    fun φ hφ => send (Axioms.Schema.replacement φ) ?_,?_,?_⟩
  · intro F CF w a Y hw wa lim strong layer ny
    exact (co_large_native_theory_l F CF hw wa lim strong layer ny).1.2 s hs
  · intro F CF w a Y hw wa lim strong layer ny
    exact (co_large_native_theory_l F CF hw wa lim strong layer ny).2.1 φ hφ
  · intro n φ ρ A
    have sat := send (Axioms.Schema.separation φ) fun F CF w a Y hw wa lim strong layer ny => by
      refine (Structure.satisfiesSentence_iff _ _).mpr fun f =>
        (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr fun v => ?_
      exact (Axioms.Schema.separation_sat_iff_d ⟨v,f⟩ φ).mpr
        ((co_large_native_theory_l F CF hw wa lim strong layer ny).2.2.1 φ ⟨v,f⟩)
    exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
      ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp
        ((Structure.satisfiesSentence_iff E _).mp sat ρ.free) ρ.bound) A
  · obtain_dep ⟨a,ha⟩ := g.inhabited
    obtain_dep ⟨e,_,_,_⟩ := il_weak_ground_image_l kp sep wf (g.proper a ha).1 ha
    have sat := (Structure.satisfiesSentence_iff E co_large_power_s).mp
      (send co_large_power_s (fun F CF _ _ _ hw wa lim strong layer ny =>
        (co_large_native_theory_l F CF hw wa lim strong layer ny).2.2.2)) (fun _ => e b)
    simpa only [co_large_power_s,sc_power_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_isPowerSet_iff,Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using sat

end YesMetaZFC.SetTheory.Pmax
