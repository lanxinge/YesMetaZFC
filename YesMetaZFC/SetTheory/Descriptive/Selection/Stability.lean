import YesMetaZFC.SetTheory.Descriptive.Selection.Kernel

/-! # 删点过程在 Hartogs 界以内稳定

阶段 i 同时检验此前的每一轮。若两轮相同，后一轮的检验
已经保证这个集合可以回答自身的全部要求。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {P D U V B R A X Y G H T S E W L N J Q : M.Domain}
variable {ω μ θ ι κ ν ξ γ α β η ζ σ τ δ π i j a b x y z t u v p q r s g h k' F f e d c : M.Domain}

private set_predicate Dpc_step_d / dpc_step_m (P D F U) in M :=
  ⟪∀ p, p ∈ U ↔ p ∈ P ∧ ∀ j V, rd_entry0_sat_l(j,V,F) → Dpc_next_d(D,V,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ dpc_kernel_l (P D : M.Domain) : ∃ U α B F, Dpc_kernel_d P D U α B F := by
  obtainₛ B,pow := ⟪𝒫(P)⟫
  obtain_dep ⟨α,bound⟩ := ZF.exists_hartogsNumber Z I B
  let φ : BinarySchema 2 := {code := closedₛ dpc_step_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨fun i => [P,D].get i,fun _ => D⟩
  have sat F U : φ.denote ρ F U ↔ Dpc_step_d P D F U := readₛ dpc_step_sat_l (hE := Z.1) ..
  obtain_dep ⟨F,rec'⟩ := ZF.recursiveSequence_exists Z I ρ φ (by
    intro H _
    obtainₛ U,stage := ⟪p ∈ P | ∀ j V, rd_entry0_sat_l(j,V,H) → Dpc_next_d(D,V,p)⟫
    exact ⟨U,(sat H U).mpr stage,fun V hv =>
      Z.1.eq_of_same_members V U fun p => (((sat H V).mp hv) p).trans (stage p).symm⟩) bound.1
  have dom {i U} (iu : Rd_entry_d i U F) := (rec'.1.2.2 i).mpr ⟨U,iu⟩
  have rule {i U} (iu : Rd_entry_d i U F) (p : M.Domain) :
      M.mem p U ↔ M.mem p P ∧ ∀ j, M.mem j i → ∀ V, Rd_entry_d j V F → Dpc_next_d D V p := by
    obtain_dep ⟨H,res,val⟩ := rec'.2 i (dom iu) U iu
    refine (((sat H U).mp val) p).trans (and_congr_right fun _ => ⟨?_,?_⟩)
    · exact fun h j ji V jv => h j V ((res.2 j V).mpr ⟨ji,jv⟩)
    · exact fun h j V e => h j ((res.2 j V).mp e).1 V ((res.2 j V).mp e).2
  have sub {i U} (iu : Rd_entry_d i U F) : M.MemberSubset U P := fun p h => ((rule iu p).mp h).1
  have inB {i U} (iu : Rd_entry_d i U F) := (pow U).mpr (sub iu)
  have fn : M.IsSetFunctionFromTo I F α B :=
    ⟨rec'.1.2.1,rec'.1.2.2,fun i ia => ((rec'.1.2.2 i).mp ia).imp fun _ h => ⟨inB h,h⟩⟩
  have keep {i U} (iu : Rd_entry_d i U F) p (hp : M.mem p P) (prev : Dpc_before_d D F B i p) :=
    (rule iu p).mpr ⟨hp,fun j ji V jv => prev j ji V (inB jv) jv⟩
  have repeat' : ∃ i j U, M.mem i j ∧ Rd_entry_d i U F ∧ Rd_entry_d j U F := by
    apply Classical.byContradiction
    intro no
    apply bound.not_cardinalLessOrEqual k
    refine ⟨F,fn,fun i j U iu ju => ?_⟩
    rcases bound.1.compare_eq_l Z.1 (dom iu) (dom ju) with eq | ij | ji
    · exact eq
    · exact (no ⟨i,j,U,ij,iu,ju⟩).elim
    · exact (no ⟨j,i,U,ji,ju,iu⟩).elim
  obtain_dep ⟨i,j,U,ij,iu,ju⟩ := repeat'
  exact ⟨U,α,B,F,bound.1,fn0_of_function_l k fn,sub iu,
    fun p pu => ((rule ju p).mp pu).2 i ij U iu,fun _ _ _ _ ev => keep ev,
    fun p hp prev => keep iu p hp fun t ti => prev t (bound.1.transitive _ (dom iu) _ ti)⟩

end YesMetaZFC.SetTheory.Descriptive
