import YesMetaZFC.SetTheory.Stationary.CountableSharpCompare
import YesMetaZFC.SetTheory.Stationary.CountableSharpShellQuotient

/-! # 原小滤子与原塔滤子的完整实数 sharp 比较 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
local notation "Ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 由塔扩张中实际的小滤子及其旧壳恢复地面泛型，再分别构造完整实数集和 sharp。
    两个 sharp 分别等于同一比较高度对实际对称实数名的顶条件判定，并保留各自的全内部长度项秩。
    塔侧决定集限制到小扩张的任务域像，恰为小扩张的决定集像。 -/
theorem cr_shell_sharp_l {ω η B S L o κ P R Q T b : M.Domain}
    {ρ m α U K χ V X : M.Domain} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (height : M.IsSetFunctionFromTo I η ω L) (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (lim : M.IsLimitOrdinal ρ) (bound : ∀ i d, Rd_entry_d i d η → M.mem d ρ)
    (below : M.mem ρ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (κa : M.mem κ α) (αm : M.mem α m) (wα : M.mem ω α)
    (regα : M.IsRegularCardinal I α) (strα : M.IsStrongLimitCardinal I α)
    (rU : V_d I α U) (bU : M.mem B U) (sU : M.mem S U)
    (p : Fp_product_d Z ω η B S) (rankκ : V_d I κ K)
    (pK : M.mem P K) (rK : M.mem R K)
    (χκ : M.mem χ κ) (rankχ : V_d I χ V) (sub : M.MemberSubset V X)
    (qV : M.mem Q V) (tV : M.mem T V)
    (O : Cond_order_d M P R P) (OQ : Cond_order_d M Q T Q)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (gb : G b)
    (i : M.Domain → (Ext M Z P R P G).Domain) (ii : Function.Injective i)
    (ifull : ∀ a x, (Ext M Z P R P G).mem x (i a) ↔ ∃ s, M.mem s a ∧ i s = x)
    (ic : ∀ a t, Check_d M b a t → Qval_d M P R P G t (i a))
    {Y : (Ext M Z P R P G).Domain} (filter : Gset_d (i Q) (i T) (i Q) (i X) Y) :
    let F := Ext M Z P R P G
    let E := Ext M Z Q T Q (fun q => F.mem (i q) Y)
    let ZF₀ := preserves_zf_l O Z g
    ∃ small : Generic_d M Q T Q (fun q => F.mem (i q) Y),
    let ZE := preserves_zf_l OQ Z small
    let K := kp_pair_l (ZF.modelsKP ZE)
    let J := kp_pair_l (ZF.modelsKP ZF₀)
    ∃ (c : M.Domain) (k : M.Domain → E.Domain) (l : E.Domain → F.Domain)
      (A J₀ D n : E.Domain) (A' J₁ D' s : F.Domain),
      F.MemberSubset Y (i Q) ∧ F.mem (i c) Y ∧
      Function.Injective k ∧ (∀ a x, E.mem x (k a) ↔ ∃ d, M.mem d a ∧ k d = x) ∧
      (∀ a u, Check_d M c a u → Qval_d M Q T Q (fun x => F.mem (i x) Y) u (k a)) ∧
      Function.Injective l ∧ (∀ a x, F.mem x (l a) ↔ ∃ d, E.mem d a ∧ l d = x) ∧ (∀ a, l (k a) = i a) ∧
      E.IsRegularCardinal K (k α) ∧ F.IsRegularCardinal J (i α) ∧
      Rp_name_d ZE (k ω) (k η) (k B) n ∧ Rp_name_d ZF₀ (i ω) (i η) (i B) s ∧
      Baire_d K (k ω) A ∧ Baire_d J (i ω) A' ∧
      Cr_task_domain_d K (k ω) A J₀ ∧ Cr_task_domain_d J (i ω) A' J₁ ∧
      Cr_sharp_club_d ZE (k ω) A (k α) D ∧ Cr_sharp_club_d ZF₀ (i ω) A' (i α) D' ∧
      Cr_sharp_decision_d (k ω) (k α) (k B) (k S) n J₀ D ∧
      Cr_sharp_decision_d (i ω) (i α) (i B) (i S) s J₁ D' ∧
      (∀ r, E.mem r D ↔ Cr_top_d (k ω) (k α) (k B) (k S) n r) ∧
      (∀ r, F.mem r D' ↔ Cr_top_d (i ω) (i α) (i B) (i S) s r) ∧
      (∀ r, (E.mem r J₀ ↔ F.mem (l r) J₁) ∧
        (Cr_sharp_d ZE (k ω) A (k α) r ↔ Cr_sharp_d ZF₀ (i ω) A' (i α) (l r))) ∧
      Sp_inter_d (l J₀) D' (l D) ∧
      Cr_long_d (preserves_zfc_l OQ CM small) (k ω) A (fun r => E.mem r D) ∧
      Cr_long_d (preserves_zfc_l O CM g) (i ω) A' (fun r => F.mem r D') := by
  classical
  let F := Ext M Z P R P G
  let E := Ext M Z Q T Q (fun q => F.mem (i q) Y)
  have wd := seq.woodin o κ row
  obtain ⟨w,_,hw',wκ,reg,strong,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members _ _ (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  have within : F.MemberSubset Y (i Q) := fun _ h => (filter.proper _ h).1
  -- 原壳已包含小偏序的所有地面稠密集。
  have small : Generic_d M Q T Q (fun q => F.mem (i q) Y) :=
    Gset_d.ground_global_l Z (preserves_zf_l O Z g).1 i ii ifull OQ
      (fun D hd => sub D (v_subset_mem_l I rankχ qV (fun q hq => (hd.1 q hq).1))) filter
  obtain ⟨τ,_,ty⟩ := value_name_l Y
  have lowK := ZF.v_mono_l I Z rankχ rankκ (reg.isCardinal.1.transitive.memberSubset χκ)
  have qK := lowK _ qV
  have tK := lowK _ tV
  obtain ⟨μ,hμ,qsize⟩ := ZFC.inaccessible_member_small_l CM hw wκ reg strong rankκ qK
  obtain ⟨β,βκ,_,size⟩ := ZFC.inaccessible_member_small_l CM hw wκ reg strong rankκ pK
  obtain ⟨a,incl⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset βκ)
  have psize := ZF.exists_compositionInjection Z I size incl
  obtain ⟨c,hc,k,ki,kf,kc,l,li,lf,base,n,s,hn,hs,top⟩ :=
    cr_shell_top_l CM hw height empty row ⟨reg.isCardinal,wκ⟩ p O OQ psize hμ qsize
      g gb i ii ifull ic ty within small
  have low j d (jd : Rd_entry_d j d η) : M.MemberSubset κ d := by
    have oj := height.input_mem_of_pairMember jd
    by_cases e : j = o
    · subst j
      have eq := height.1.2 o κ d row jd
      exact eq ▸ fun _ h => h
    · have oj' := (hw.isOrdinal (ZF.modelsKP Z)).mem oj
      have ne : ∃ x, M.mem x j := by
        apply Classical.byContradiction
        intro hn
        exact e (Z.1.eq_of_same_members _ _ (fun a => ⟨fun ha => (hn ⟨a,ha⟩).elim,fun ha => (empty a ha).elim⟩))
      have jo := oj'.empty_mem_of_nonempty (ZF.modelsKP Z) ne empty
      exact ((lim.1.mem (bound j d jd)).transitive.memberSubset (seq.increasing o j κ d jo row jd))
  have inc i j a b (s : M.SuccessorOf j i) (ia : Rd_entry_d i a η) (jb : Rd_entry_d j b η) :=
    seq.increasing i j a b s.predecessor_mem ia jb
  obtain ⟨W₀,A,ν₀,S₀,ac₀,B₀⟩ := sh12_extension_budget_l CM hw height seq.woodin inc lim bound below
    meas acc αm wα regα strα rU bU sU p (regα.isCardinal.1.transitive κ κa μ hμ) qsize OQ
    rankκ qK tK qK low small hc k ki kf kc hn
  obtain ⟨W₁,A₁,ν₁,S₁,ac₁,B₁⟩ := sh12_extension_budget_l CM hw height seq.woodin inc lim bound below
    meas acc αm wα regα strα rU bU sU p κa psize O rankκ pK rK pK low g gb i ii ifull ic hs
  have right : Sh12_budget_d (preserves_zf_l O Z g) (l (k ω)) (i η) (i L) (i ρ) (i m) W₁
      (l (k B)) (l (k S)) s A₁ (l (k α)) ν₁ S₁ := by
    simpa only [base] using B₁
  have point x : Cr_top_d (k ω) (k α) (k B) (k S) n x ↔
      Cr_top_d (l (k ω)) (l (k α)) (l (k B)) (l (k S)) s (l x) := by
    simpa only [base] using top α x
  obtain ⟨J₀,J₁,D,D₁,j₀,j₁,d₀,d₁,long₀,long₁,c₀,c₁,law₀,law₁,agree,trace⟩ :=
    B₀.compare_l (preserves_zfc_l OQ CM small) (preserves_zfc_l O CM g) l li lf right ac₀ ac₁ point
  refine ⟨small,c,k,l,A,J₀,D,n,A₁,J₁,D₁,s,within,hc,ki,kf,kc,li,lf,base,B₀.regular,B₁.regular,
    hn,hs,B₀.reals,B₁.reals,j₀,?_,d₀,?_,c₀,?_,law₀,?_,?_,trace,long₀,?_⟩
  · simpa only [base] using j₁
  · simpa only [base] using d₁
  · simpa only [base] using c₁
  · simpa only [base] using law₁
  · simpa only [base] using agree
  · simpa only [base] using long₁

end YesMetaZFC.SetTheory.Stationary
