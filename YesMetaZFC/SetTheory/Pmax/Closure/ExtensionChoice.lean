import YesMetaZFC.SetTheory.Pmax.Closure.PowersetExtension
import YesMetaZFC.SetTheory.InnerModel.Relative.WellOrderedSeed
import YesMetaZFC.SetTheory.Card.Finite

/-! # Pmax 的实际泛型扩张满足 ZFC，保持第一不可数序数与实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "LR" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

/-- (E9) 第一不可数幂集的实际良序给相对构造的传递起层一个良序。 -/
theorem co_pmax_zfc_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (LR).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      ∀ G, Generic_d LR B R B G →
        let E := extension_l LR W B R B G
        ∃ CE : E.Models ZFC, ∃ j : (LR).Domain → E.Domain,
          (∀ a, Gval_d LR B R B G a (j a)) ∧ E.IsOmega (j w) ∧
          E.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (j k) (j w) ∧
          ∃ r : (LR).Domain, r.val = B₀ ∧ Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (j w) (j r) := by
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ord,powerset⟩ :=
    co_pmax_powerset_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,ord,fun G gen => ?_⟩
  dsimp only
  let E := extension_l LR W B R B G
  obtain_dep ⟨ZE,j,P,S,μ,f,_,_,_,gv,ωE,hκE,reals,pow,seed,oμ,inj,_,all⟩ := powerset G gen
  let K := ZF.modelsKP ZE
  let J := kp_pair_l K
  obtain_dep ⟨D,insert⟩ := KP.exists_insert K P P
  have trans : E.TransitiveSet D := by
    intro x hx y hy
    refine (insert y).mpr (Or.inl ?_)
    rcases (insert x).mp hx with hx | rfl
    · have yκ := (pow x).mp hx y hy
      exact (pow y).mpr (hκE.1.transitive y yκ)
    · exact hy
  have tcD : Tc_d P D := ⟨trans,(insert P).mpr (Or.inr rfl),fun T tT pT y hy =>
    ((insert y).mp hy).elim (fun yp => tT P pT y yp) (fun eq => eq.symm ▸ pT)⟩
  have eq := tc_unique_l ZE.1 tcD seed
  obtain_dep ⟨ν,oν,succ⟩ := KP.ordinal_successor_l K oμ
  obtain_dep ⟨g,ginj⟩ := ZF.insert_bound_l J ZE succ ⟨f,inj⟩ insert
  have choice : E.SatisfiesSentence Axioms.choice :=
    la_wellordered_seed_choice_l ZE seed.1 oν (eq ▸ ginj) all
  have CE : E.Models ZFC := ⟨ZE.1,fun s hs => by
    cases hs with
    | zf h => exact ZE.2 s h
    | choice => exact choice⟩
  exact_pack ⟨CE,j,gv,ωE,hκE,reals⟩

end YesMetaZFC.SetTheory.Pmax
