import YesMetaZFC.SetTheory.Pmax.Closure.WitnessGeneric
import YesMetaZFC.SetTheory.Pmax.Closure.ExtensionChoice

/-! # 原小力迫推出 Pmax 最大性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "L" => InnerModel.Relative.lr_model_zf_l Z
local_alias "k" => ZF.modelsKP L

/-- 原 Pmax 最大性的结论使用原泛型名字商、该商自己的两个 Hartogs 高度及非平稳理想。 -/
noncomputable def Co_pmax_max_d (ω Ω z B₀ : M.Domain) (A₀ : (N).Domain) (ψ : Co_matrix_m 2) : Prop :=
  ∃ w h z₀ C S : (N).Domain, w.val = ω ∧ h.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d L w h z₀ C S ∧
      ∀ G₀, Generic_d N C S C G₀ →
        let E := extension_l N L C S C G₀
        ∃ CE : E.Models ZFC, ∃ j : (N).Domain → E.Domain, ∃ NS μ,
          (∀ a, Gval_d N C S C G₀ a (j a)) ∧ E.IsOmega (j w) ∧
          E.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (j h) (j w) ∧
          (∃ r : (N).Domain, r.val = B₀ ∧ Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (j w) (j r)) ∧
          Ns_ideal_d (j h) NS ∧ E.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) μ (j h) ∧
          ∀ x, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) μ x →
            ∃ y, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) μ y ∧
              Co_matrix_truth_d NS (j A₀) ψ (Fin.cases x fun _ => y)

/-- 同一个原 Pmax 偏序的每个 L(ℝ) 泛型名字商都满足 ZFC 与带实数参数的矩阵。
    小偏序力迫句经可数初等反射给出见证，理想是最终名字商自己的非平稳理想。 -/
theorem co_pmax_max_forced_l {ω Ω Λ m B₀ K₀ V W τ Y W' ρ B R b z : M.Domain} {A₀ : (N).Domain}
    (d : Co_family_budget_d CM ω Ω Λ A₀.val) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A₀.val B₀) (ψ : Co_matrix_m 2)
    (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (tn : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,d.Q,d.F,d.Tpos].get i) (tn i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨tn,fun _ => B⟩ b) :
    Co_pmax_max_d CM ω Ω z B₀ A₀ ψ := by
  obtain_dep ⟨w,h,z₀,C,S,ew,eh,ez,hwN,_,ord,outer⟩ := co_pmax_lr_l CM wf hw zero hΩ
  obtain_dep ⟨w₁,h₁,z₁,C₁,S₁,ew₁,eh₁,ez₁,ord₁,ideal⟩ :=
    co_pmax_generic_ideal_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  obtain_dep ⟨w₂,h₂,z₂,C₂,S₂,ew₂,eh₂,ez₂,ord₂,choice⟩ :=
    co_pmax_zfc_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  have e₁ : w₁ = w := Subtype.ext (ew₁.trans ew.symm)
  have f₁ : h₁ = h := Subtype.ext (eh₁.trans eh.symm)
  have g₁ : z₁ = z₀ := Subtype.ext (ez₁.trans ez.symm)
  have e₂ : w₂ = w := Subtype.ext (ew₂.trans ew.symm)
  have f₂ : h₂ = h := Subtype.ext (eh₂.trans eh.symm)
  have g₂ : z₂ = z₀ := Subtype.ext (ez₂.trans ez.symm)
  subst w₁ h₁ z₁ w₂ h₂ z₂
  obtain ⟨eC₁,eS₁⟩ := co_generic_poset_eq_l L ord₁ ord
  obtain ⟨eC₂,eS₂⟩ := co_generic_poset_eq_l L ord₂ ord
  subst C₁ S₁ C₂ S₂
  refine_pack ⟨w,h,z₀,C,S,ew,eh,ez,ord,fun G₀ gen₀ => ?_⟩
  dsimp only
  let i : (N).Domain → M.Domain := Subtype.val
  have ii : Function.Injective i := fun _ _ h => Subtype.ext h
  have im := lr_inclusion_full_l Z
  have hw' : M.IsOmega (i w) := (show i w = ω from ew).symm ▸ hw
  have hΩ' : M.IsHartogsNumber I (i h) (i w) := (show i w = ω from ew).symm ▸ (show i h = Ω from eh).symm ▸ hΩ
  have zeroN y (hy : (N).mem y z₀) : False := zero (i y) (ez ▸ (image_member_l i ii im).mpr hy)
  obtain_dep ⟨_,_,_,_,_,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have cover y (hy : Hmem_d I (i h) y) : ∃ t, i t = y :=
    ((hc y).mp (show Hmem_d I Ω y from eh ▸ hy)).imp fun _ ht => ht.1
  obtain_dep ⟨ZE,j,a,NS,ji,jf,gv,ow,oh,_,ns,roots,_,_,trace,μ,hμ,pick⟩ := ideal G₀ gen₀
  obtain_dep ⟨CE,j₀,gv₀,_,_,r,br,reals⟩ := choice G₀ gen₀
  have same : j₀ = j := funext fun y => (gv₀ y).unique_l ord.order L gen₀ (gv y)
  subst j₀
  have real x (hx : (extension_l N L C S C G₀).mem x (j A₀)) : Fn0_d (j w) (j w) x := by
    obtain ⟨y,hy,rfl⟩ := (jf A₀ x).mp hx
    have yr : (N).mem y r := (image_member_l i ii im).mp (show M.mem (i y) (i r) from
      (show i r = B₀ from br).symm ▸ sub (i y) ((image_member_l i ii im).mpr hy))
    exact fn0_of_function_l (ZF.modelsKP ZE) ((reals.2 _).mp ((image_member_l j ji jf).mpr yr))
  refine_pack ⟨CE,j,NS,μ,gv,ow,oh,⟨r,br,reals⟩,ns,hμ,fun x hx => ?_⟩
  obtain_dep ⟨p,gp,P,x₀,_,T,Q,F,H,u,U,root,xx⟩ := pick x hx
  have dense := cl_witness_dense_lr_l CM d wf hw hΩ zero ew eh ez ord outer P x₀.property ψ
    rank bV rV oβ pow size τβ prod pow' size' ρβ O hb tn names forces
  exact cl_witness_generic_l L ZE CM i ii im j ji jf wf hwN hw' ow hΩ' zeroN cover ord gen₀ gp P root xx
    oh.1 hμ real roots trace ψ dense

end YesMetaZFC.SetTheory.Pmax
