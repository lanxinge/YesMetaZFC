import YesMetaZFC.Model.Forcing.Ground.RankRealNames
import YesMetaZFC.SetTheory.HereditaryAlgebra

/-! # 初始树的小传递源覆盖扩张中的全部实数名 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ck_bound_hereditary_l {ω κ H P b D τ : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (above : M.mem ω κ) (hH : H_d I κ H)
    (pH : M.mem P H) (dH : M.mem D H)
    (ready : ∀ d s, M.mem d D → Check_d M b d s → M.mem s H)
    (name : Ck_bound_d P b D τ) : M.mem τ H := by
  have tr := ZF.h_transitive_l I Z hH
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I D P
  have xH := ZFC.h_product_l zC hw reg above hH dH pH prod
  obtain ⟨μ,hμ,small⟩ := ZF.hmem_size_l I Z ((hH X).mp xH)
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := {code := closedₛ set[3] ⟪∃ s p d,
    ⌜kpair0_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,s,p) ∧
    ⌜kpair0_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,d,p) ∧
    ⌜check_m⌝ₚ(⌜(.bound 2 : Term 3)⌝ₛ,d,s)⟫}
  have sat v w : φ.denote ρ v w ↔ ∃ s p d,
      KPair_d M v s p ∧ KPair_d M w d p ∧ Check_d M b d s := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,check_sat_l M Z.1,Definitional.Term.eval_weaken]
    rfl
  have complete v (hv : M.mem v τ) : ∃ w, M.mem w X ∧ φ.denote ρ v w := by
    obtain ⟨s,p,d,sp,hp,hd,check⟩ := name v hv
    obtain ⟨w,dp⟩ := (I).total d p
    exact ⟨w,(prod w).mpr ⟨d,hd,p,hp,dp⟩,(sat v w).mpr ⟨s,p,d,sp,dp,check⟩⟩
  have unique v w w' (h : φ.denote ρ v w) (h' : φ.denote ρ v w') : w = w' := by
    obtain ⟨s,p,d,sp,dp,ds⟩ := (sat v w).mp h
    obtain ⟨s',p',d',sp',dp',ds'⟩ := (sat v w').mp h'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
    have eq := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) b d d' s ds ds'
    exact (I).unique dp (eq.symm ▸ dp')
  obtain ⟨F,fn,edges⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := τ) (target := X)
    (fun v hv => (complete v hv).imp fun _ h => h.2) (fun v _ => unique v)
    (fun v w hv h => (complete v hv).elim fun w' h' => unique v w' w h'.2 h ▸ h'.1)
  have inj : M.IsSetInjectionFromTo I F τ X := ⟨fn,by
    intro v v' w vw vw'
    obtain ⟨s,p,d,sp,dp,ds⟩ := (sat v w).mp ((edges v w).mp vw).2
    obtain ⟨s',p',d',sp',dp',ds'⟩ := (sat v' w).mp ((edges v' w).mp vw').2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dp dp'
    have eq := check_unique_l M Z.1 (check_ind_l M Z) b d s s' ds ds'
    exact (I).unique sp (eq.symm ▸ sp')⟩
  obtain ⟨G,hG⟩ := small
  apply ZFC.h_small_closed_l I zC hw reg above hH ?_ hμ (ZF.exists_compositionInjection Z I inj hG)
  intro v hv
  obtain ⟨s,p,d,sp,hp,hd,check⟩ := name v hv
  exact ZFC.h_kpair_l zC hw reg above hH sp (ready d s hd check) (tr P pH p hp)

/-- 规范检查名及原小力迫的规范子集名字都保留遗传小性，整个名字库的幂集大小无须受界。 -/
theorem ck_bound_small_l {ω κ H P b D τ : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (above : M.mem ω κ) (hH : H_d I κ H)
    (pH : M.mem P H) (hb : M.mem b P) (dH : M.mem D H)
    (name : Ck_bound_d P b D τ) : M.mem τ H := by
  let ρ : Env M 2 := ⟨fun i => [b,H].get i,fun _ => b⟩
  let φ : UnarySchema 2 := {
    code := closedₛ .imp (.mem .newest (.bound 2))
      (.forallE (.imp (check_m (.bound 2) (.bound 1) .newest) (.mem .newest (.bound 3)))) }
  have sat x : φ.denote ρ x ↔ M.mem x H → ∀ t, Check_d M b x t → M.mem t H := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_mem_iff,check_sat_l M Z.1]
    rfl
  have tr := ZF.h_transitive_l I Z hH
  have ready := (check_ind_l M Z) φ ρ (fun x ih => (sat x).mpr (by
    intro hx t ct
    apply ck_bound_hereditary_l zC hw reg above hH pH hx
      (fun d s hd ds => (sat d).mp (ih d hd) (tr x hx d hd) s ds)
    intro v hv
    obtain ⟨d,s,hd,ds,pair⟩ := (check_mem_l M Z.1 (check_ind_l M Z) ct v).mp hv
    exact ⟨s,b,d,pair,hb,hd,ds⟩))
  exact ck_bound_hereditary_l zC hw reg above hH pH dH
    (fun d s hd ds => (sat d).mp (ready d) (tr D dH d hd) s ds) name

/-- 只要实际传递源包含 Hκ，原小力迫的每个新实数在源中已有名字和精确求值。 -/
theorem Smem_d.hereditary_real_names_l {ω κ H c X R : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (above : M.mem ω κ) (hered : H_d I κ H)
    (source : Smem_d I c X R) (trans : M.TransitiveSet X) (contains : M.MemberSubset H X)
    (native : (smdl_structure_l I (R := R) source.1.2.1).Models ZF)
    {P T : (smdl_structure_l I (R := R) source.1.2.1).Domain}
    (pH : M.mem P.val H) (wX : M.mem ω X)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P T P)
    {G : M.Domain → Prop} (gen : Generic_d M P.val T.val P.val G)
    (k : M.Domain → (Internal.extension_l M Z P.val T.val P.val G).Domain)
    (ground : ∀ a, Gval_d M P.val T.val P.val G a (k a)) :
    let N := smdl_structure_l I (R := R) source.1.2.1
    let W := Internal.extension_l M Z P.val T.val P.val G
    let w : N.Domain := ⟨ω,wX⟩
    Generic_d N P T P (G ∘ Subtype.val) ∧
      ∀ x : W.Domain, Fn0_d (k ω) (k ω) x → ∃ τ,
        Fn_value_d native (k ∘ Subtype.val) P T P w τ (G ∘ Subtype.val) x := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  let W := Internal.extension_l M Z P.val T.val P.val G
  let w : N.Domain := ⟨ω,wX⟩
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I source trans
  have g := gen.ground_pull_l (ZF.modelsKP native) Z.1 Subtype.val inj full
  have O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val inj full O
  let ZW := preserves_zf_l O' Z gen
  obtain ⟨b,hb⟩ := g.inhabited
  have hbP := (gen.proper b.val hb).1
  obtain ⟨j,jc,jf,ji⟩ := check_map_l O' Z gen hb
  have eq : j = k := funext fun a => (gval_check_map_l O' Z gen hb j jc a (k a)).mp (ground a)
  subst j
  obtain ⟨D,square⟩ := ZF.exists_cartesianProduct native (kp_pair_l (ZF.modelsKP native)) w w
  have sq := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) Subtype.val inj full square
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hered above
  have dH := ZFC.h_product_l zC hw reg above hered wH wH sq
  obtain ⟨A,pool⟩ := ck_pool_exists_l Z hbP D.val
  obtain ⟨t,check,_,_⟩ := zf_check_l M Z hbP D.val
  have sqW := image_product_l (hEN := ZW.1) (hPN := KP.exists_pair (ZF.modelsKP ZW)) k ji jf sq
  refine ⟨g,fun x real => ?_⟩
  have sub : W.MemberSubset x (k D.val) := by
    intro v hv
    obtain ⟨a,ha,d,hd,pair⟩ := real.1 v hv
    exact (sqW v).mpr ⟨a,ha,d,hd,pair⟩
  obtain ⟨τ,hτ,value⟩ := pool.represent_l Z O' hbP check gen (jc D.val t check) sub
  have bounded := (pool τ).mp hτ
  let τ₀ : N.Domain := ⟨τ,contains τ (ck_bound_small_l zC hw reg above hered pH hbP dH bounded)⟩
  have boundN := (image_ck_bound_l native Z Subtype.val inj full).mpr (show Ck_bound_d P.val b.val D.val τ₀.val from bounded)
  exact ⟨τ₀,boundN.real_pull_l native Z Subtype.val inj full square O g gen (fun _ => Iff.rfl) hb k ground value real⟩

end YesMetaZFC.Model.Forcing.Internal
