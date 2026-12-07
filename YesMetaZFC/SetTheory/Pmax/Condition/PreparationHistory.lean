import YesMetaZFC.SetTheory.Pmax.Condition.PreparationArchive
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPreservationCollapse
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMACollapse
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPrecipCollapse
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargeTheory
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationLargeBranch
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationCommonOmega
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationExtensionBudget
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationRepresentatives
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationIterationLocal
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationIterationSection
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationIterationUniform
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationSmallTheory
import YesMetaZFC.SetTheory.Pmax.Condition.ConstructibleParameter
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.SmallModelIterability
import YesMetaZFC.SetTheory.Pmax.Iteration.PrecipitousImage
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorBudget
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryPower
import YesMetaZFC.SetTheory.Pmax.Hull.BranchOmega
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.Ideal.WeakExtensionCode
import YesMetaZFC.Model.SetTheory.Internal.MemberCut

/-! # 共用准备泛型中的原历史与精确末理想 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Descriptive LargeCardinal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在同一个准备滤子下恢复原档案、精确末理想和第一不可数序数。
    实际准备给出小壳的 MA 及两侧末理想的 precipitous 性。
    共用准备给出可数传递覆盖闭性和两侧截面预算。大壳保留高度，
    因而同一精确末理想上的每条小史都有一份实际良基提升。 -/
theorem co_preparation_history_l {ω Ω χ H a D C c₀ R₀ K N c d R S f j Q T p q P J Q' T' U : M.Domain}
    {v : Fin 29 → M.Domain} (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ)
    (hC : H_d I χ C) (cut : Smem_d I c₀ C R₀)
    (outer : Smem_d I a H D) (trH : M.TransitiveSet H)
    (small : Smem_d I c K R) (big : Smem_d I d N S) (trK : M.TransitiveSet K) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d a N H f) (kC : Rd_entry_d K C f) (back : Smap_d I ω c c₀ K C j)
    (wf : _root_.WellFounded M.mem)
    (kK : (smdl_structure_l I (R := R) small.1.2.1).Models KP)
    (kN : (smdl_structure_l I (R := S) big.1.2.1).Models KP)
    (sepK : Sep_schema_d (smdl_structure_l I (R := R) small.1.2.1))
    (powerK : ∀ X, ∃ P, (smdl_structure_l I (R := R) small.1.2.1).IsPowerSetOf P X)
    (sepN : Sep_schema_d (smdl_structure_l I (R := S) big.1.2.1))
    (powerN : ∀ X, ∃ P, (smdl_structure_l I (R := S) big.1.2.1).IsPowerSetOf P X)
    (qK : M.mem Q K) (tK : M.mem T K)
    (O : Cond_order_d M Q T Q) (pq : M.mem p Q) (pu : M.mem p U)
    (gK : Generic_d (smdl_structure_l I (R := R) small.1.2.1) ⟨Q,qK⟩ ⟨T,tK⟩ ⟨Q,qK⟩ (fun x => M.mem x.val U))
    (gN : let sub := trN K (map.1.1.input_mem_of_pairMember kC)
      Generic_d (smdl_structure_l I (R := S) big.1.2.1) ⟨Q,sub Q qK⟩ ⟨T,sub T tK⟩ ⟨Q,sub Q qK⟩
        (fun x => M.mem x.val U))
    (qj : Rd_entry_d Q Q' j) (tj : Rd_entry_d T T' j)
    (O' : Cond_order_d M Q' T' Q') (prep : Co_cut_order_d I ω Q' T' Q')
    (wj : Rd_entry_d (v 1) ω j) (κj : Rd_entry_d (v 18) Ω j) (nj : Rd_entry_d (v 19) J j)
    (hΩ : M.IsHartogsNumber I Ω ω) (pC : M.mem P C) (pow : M.IsPowerSetOf P Ω) (ns : Ns_ideal_d Ω J)
    (old : M.mem q K) (inside : ∀ i, M.mem (v i) K)
    (code : Rt_tuple_d v q) (history : Co_c1_cert0_d kp v) :
    let L := smdl_structure_l I (R := R) small.1.2.1
    let V := smdl_structure_l I (R := S) big.1.2.1
    let sub := trN K (map.1.1.input_mem_of_pairMember kC)
    let wL : _root_.WellFounded L.mem := Subrelation.wf
      (fun h => (smem_member_l I small.1 small.2 _ _).mp h) (InvImage.wf Subtype.val wf)
    let wV : _root_.WellFounded V.mem := Subrelation.wf
      (fun h => (smem_member_l I big.1 big.2 _ _).mp h) (InvImage.wf Subtype.val wf)
    L.IsOmega ⟨v 1,inside 1⟩ ∧ L.IsHartogsNumber (kp_pair_l kK) ⟨v 18,inside 18⟩ ⟨v 1,inside 1⟩ ∧
    let W := il_weak_names_l kK wL ⟨Q,qK⟩
    let E := ext_structure_l W (fun x => M.mem x.val U)
    let F := ext_structure_l (il_weak_names_l kN wV ⟨Q,sub Q qK⟩) (fun x => M.mem x.val U)
    ∃ (e : L.Domain → E.Domain) (k : E.Domain → F.Domain),
      Function.Injective e ∧ (∀ a x, E.mem x (e a) ↔ ∃ b, L.mem b a ∧ e b = x) ∧
      Function.Injective k ∧ (∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x) ∧
      (∀ a, (e a).val = ground_map_l M wf a.val) ∧ (∀ a, (k a).val = a.val) ∧
      (∀ a X, F.MemberSubset X (k a) → ∃ Y, k Y = X) ∧
      (∀ a, ∃ P, E.IsPowerSetOf P a ∧ F.IsPowerSetOf (k P) (k a)) ∧
      (∀ a b G, Fn0_d (k a) (k b) G → ∃ F, k F = G) ∧
      ∃ t₀ : V.Domain, ∃ D₀ : F.Domain,
      Ng_name_d V ⟨Q,sub Q qK⟩ ⟨K,map.1.1.input_mem_of_pairMember kC⟩ t₀ ∧
      Val_d V ⟨Q,sub Q qK⟩ (fun x => M.mem x.val U) t₀ D₀.val ∧
      F.TransitiveSet D₀ ∧ (∀ x, F.mem x D₀ ↔ ∃ a, k a = x) ∧
      ∃ (N₁ c₁ R₁ c₂ R₂ : M.Domain) (l : F.Domain → M.Domain)
          (native₁ : Smem_d I c₁ N₁ R₁) (native₂ : Smem_d I c₂ (l D₀) R₂)
          (h₁ : ∀ x, M.mem (l x) N₁) (h₂ : ∀ x, M.mem (l (k x)) (l D₀)),
      let F' := smdl_structure_l I (R := R₁) native₁.1.2.1
      let E' := smdl_structure_l I (R := R₂) native₂.1.2.1
      let l₁ : F.Domain → F'.Domain := fun x => ⟨l x,h₁ x⟩
      let l₂ : E.Domain → E'.Domain := fun x => ⟨l (k x),h₂ x⟩
      M.TransitiveSet N₁ ∧ M.TransitiveSet (l D₀) ∧ M.MemberSubset N N₁ ∧ M.mem (l D₀) N₁ ∧
      Ssub_d I c₁ c₂ N₁ R₁ (l D₀) R₂ ∧ (∀ x, M.mem x (l D₀) ↔ Rd_entry_d x (l D₀) R₁) ∧
      Function.Injective l ∧ (∀ x y, M.mem y (l x) ↔ ∃ z, F.mem z x ∧ l z = y) ∧
      (∀ y, M.mem y N₁ ↔ ∃ x, l x = y) ∧
      (∀ y, M.mem y (l D₀) ↔ ∃ x, l (k x) = y) ∧ (∀ a, l (k (e a)) = a.val) ∧
      M.MemberSubset K (l D₀) ∧
      (M.CardinalLessOrEqual I K ω → M.CardinalLessOrEqual I (l D₀) ω) ∧
      (∀ p₀, M.mem p₀ (v 28) → M.TransitiveSet (v 28) →
        (∃ g, M.mem g K ∧ M.IsSetInjectionFromTo I g (v 28) ω) → Kh_counted_in_d (l D₀) ω p₀) ∧
      (∀ {n} (φ : Formula 1 n) (ρ : Env F n), Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l l₁ ρ) φ) ∧
      (∀ {n} (φ : Formula 1 n) (ρ : Env E n), Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l l₂ ρ) φ) ∧
      let w : Fin 29 → E.Domain := fun i => e ⟨v i,inside i⟩
      let t : Fin 29 → Term 29 := .bound
      Rt_tuple_d w (e ⟨q,old⟩) ∧ Rt_tuple_d (k ∘ w) (k (e ⟨q,old⟩)) ∧
      Formula.satisfies (⟨w,fun _ => w 0⟩ : Env E 29) (co_c1_cert0_m t) ∧
      Formula.satisfies (⟨k ∘ w,fun _ => k (w 0)⟩ : Env F 29) (co_c1_cert0_m t) ∧
      E.IsOmega (w 1) ∧ E'.IsOmega (l₂ (w 1)) ∧ M.mem ω N₁ ∧
      (∀ x, Fn0_d ω ω x → (M.mem x N₁ ↔ M.mem x (l D₀))) ∧
      (∀ {θ}, H_d I θ H → M.IsLimitOrdinal θ → M.mem ω θ →
        Rd_entry_d Q Q' f → Rd_entry_d T T' f → Rd_entry_d (v 18) Ω f →
        Kh_cover_closed_d N₁ ω (l D₀)) ∧
      (∀ {μ σ θ}, H_d I θ H → M.IsStrongLimitCardinal I θ → M.IsCofinality I σ θ →
        M.mem μ σ → M.mem Ω σ → M.CardinalLessOrEqual I Q' μ →
        Rd_entry_d Q Q' f → Rd_entry_d T T' f → Rd_entry_d (v 18) Ω f →
        ∃ kF : F.Models KP, F.IsOmega (k (w 1)) ∧
          F.IsHartogsNumber (kp_pair_l kF) (k (w 18)) (k (w 1)) ∧
          Mh_sigma1_replacement_d F ∧ Sep_schema_d F ∧ (∀ A, ∃ P, F.IsPowerSetOf P A) ∧
          Mb_branch_schema_d F (k (w 18)) ∧
          F'.Models Il_source_axiom_d ∧ F'.SatisfiesSentence mh_branch_rank_s ∧
          (E'.Models Il_cut_axiom_d ∧ (∀ s, Il_regular_sentence_d.{u} s → E'.SatisfiesSentence s)) ∧
          Sc_uniform_d I ω N₁ R₁ (l₁ (k (w 18))).val ∧
          (∃ B, M.mem B (l D₀) ∧ ∀ x, M.mem x B ↔ M.mem x N₁ ∧ Fn0_d ω ω x) ∧
          (∀ P T F, M.mem P N₁ → M.mem T N₁ → Fseq_space_d I ω P F → Tree_d F T →
            ∃ B, M.mem B (l D₀) ∧ ∀ x,
              (M.mem x B ↔ M.mem x (l D₀) ∧ Tp_projection_d I ω ω P F T x) ∧
              (M.mem x N₁ → Tp_projection_d I ω ω P F T x → ∃ g, M.mem g N₁ ∧ Mh_branch_d ω P T x g)) ∧
          ∃ P : E.Domain, E.IsPowerSetOf P (w 18) ∧ Il_budget_d (k (w 18)) D₀ (k P) ∧
            Il_budget_d (l₁ (k (w 18))) (l₁ D₀) (l₁ (k P))) ∧
      (∀ {η}, Co_levy_ma_order_d I ω Ω η Q' T' →
        let ρ : Env E 2 := ⟨Fin.cases (w 1) (fun _ => w 18),fun _ => w 1⟩
        Formula.satisfies ρ co_prepared_ma_m ∧ Formula.satisfies (image_env_l l₂ ρ) co_prepared_ma_m) ∧
      (∀ kE : E'.Models KP,
        E'.IsHartogsNumber (kp_pair_l kE) (l₂ (w 18)) (l₂ (w 1)) ∧
        (∀ {X R₀ x} (src : Smem_d I (v 25) X R₀)
          (kX : (smdl_structure_l I (R := R₀) src.1.2.1).Models KP)
          (_ : Smap_d I ω (v 25) (v 20) X (v 21) (v 23))
          (_ : M.TransitiveSet X) (wX : M.mem ω X) (xX : M.mem x X)
          (kX₀ : M.mem (v 9) X) (aX : M.mem (v 26) X),
          Co_parameter_witness_d kX ⟨ω,wX⟩ ⟨v 9,kX₀⟩ ⟨v 26,aX⟩ ⟨x,xX⟩ →
          ∃ xT : M.mem x (l D₀), Co_parameter_witness_d kE (l₂ (w 1)) (l₂ (w 18)) (l₂ (w 27)) ⟨x,xT⟩)) ∧
      ∃ pair : ∀ a b, ∃ x, Pair_d E x a b,
        E.IsHartogsNumber (kpair_interpretation_l E (ext_extensional_l W (fun x => M.mem x.val U)) pair) (w 18) (w 1) ∧
      ∃ J', Ns_ideal_d (w 18) J' ∧ Ns_ideal_d (k (w 18)) (k J') ∧
        Ns_ideal_d (l₂ (w 18)) (l₂ J') ∧ Ns_ideal_d (l₁ (k (w 18))) (l₁ (k J')) ∧
        Co_ns_trace0_d (w 24) (w 21) J' ∧ Co_ns_trace0_d (k (w 24)) (k (w 21)) (k J') ∧
        Co_ns_trace0_d (v 24) (v 21) (l₂ J').val ∧
        (∀ x, M.mem x K → (M.mem x (l₂ J').val ↔ M.mem x (v 19))) ∧
        (∀ {η}, Woodin_d I η → Co_levy_ma_order_d I ω Ω η Q' T' →
          Co_precip_power_budget_d I Ω χ Q' →
          Id_precipitous_d (w 1) (w 18) J' ∧ Id_precipitous_d (k (w 1)) (k (w 18)) (k J') ∧
          Id_precipitous_d (l₂ (w 1)) (l₂ (w 18)) (l₂ J') ∧
          Id_precipitous_d (l₁ (k (w 1))) (l₁ (k (w 18))) (l₁ (k J')) ∧
          Id_ideal_d (l₁ (k (w 18))) (l₁ (k J')) ∧ Id_nonprincipal_d (l₁ (k (w 18))) (l₁ (k J')) ∧
          Id_ideal_d (l₂ (w 18)) (l₂ J') ∧ Id_nonprincipal_d (l₂ (w 18)) (l₂ J') ∧
          Id_normal_d (l₂ (w 18)) (l₂ J')) ∧
        (∀ {μ σ θ η}, H_d I θ H → M.IsStrongLimitCardinal I θ → M.IsCofinality I σ θ →
          M.mem μ σ → M.mem Ω σ → M.CardinalLessOrEqual I Q' μ →
          Rd_entry_d Q Q' f → Rd_entry_d T T' f → Rd_entry_d (v 18) Ω f →
          Woodin_d I η → Co_levy_ma_order_d I ω Ω η Q' T' → Co_precip_power_budget_d I Ω χ Q' →
          M.MemberSubset Ω N → ∀ z, (∀ x, ¬ M.mem x z) →
          Co_iterable_d Z ω Ω z c₂ (l₂ (w 18)).val (l₂ J').val ∧
          ∀ α T₁ Q₁ G₁ H₁, (∀ i, M.mem i α → i = Ω ∨ M.mem i Ω) →
            It_diagram_d I ω α T₁ Q₁ G₁ → (∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T₁) →
            Rd_entry_d z c₂ Q₁ → Il_input_successors_d Z ω α Q₁ G₁ z (l₂ (w 18)).val (l₂ J').val H₁ →
            Il_input_limits_d Z α Q₁ G₁ →
            ∃ Q₂ G₂ A₂ F₂, Il_lifted_d Z ω z (l₂ (w 18)).val (l₂ J').val H₁ c₁ (l D₀) (l D₀)
              (fun i : Fin 8 => [α,T₁,Q₁,G₁,Q₂,G₂,A₂,F₂].get i) ∧
              ∀ i b Y S, Rd_entry_d i b Q₂ → ∀ row : Smdl_d I b Y S,
                WellFounded (smdl_structure_l I (R := S) row.2.1).mem) := by
  dsimp only
  obtain_dep ⟨e,k,ei,ef,ki,kf,kv,ev,cover,_,slice,tuple,tuple',h,h',last,_,J₁,n₁,n₂⟩ :=
    co_preparation_archive_l Z hw reg.isLimitOrdinal hC outer trH small big trK trN
      map kC wf kK kN sepK powerK sepN powerN qK tK O pq pu gK gN old inside code history
  obtain_dep ⟨t₀,D₀,tn,tD,trD,range⟩ := slice
  let L := smdl_structure_l I (R := R) small.1.2.1
  let V := smdl_structure_l I (R := R₀) cut.1.2.1
  let wL : _root_.WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I small.1 small.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  obtain_dep ⟨P₀,pk,Pj,_⟩ := mh_given_power_collapse_l Z hw cut (ZF.h_transitive_l I Z hC) small trK back κj pC pow
  have pk₀ := trK Q qK p pq
  obtain_dep ⟨p',pj⟩ := (back.1.1.2.1 p).mp pk₀
  have pQ' : M.mem p' Q' := (back.member_l I Z hw small cut pj qj).mp pq
  have pne : p' ≠ Q' := fun h => KP.mem_irrefl_d kp Q' (h ▸ pQ')
  let v₀ : Fin 4 → L.Domain := Fin.cases ⟨v 18,inside 18⟩ (Fin.cases ⟨v 1,inside 1⟩
    (Fin.cases ⟨P₀,pk⟩ (Fin.cases ⟨v 19,inside 19⟩ (fun i => Fin.elim0 i))))
  let w₀ : Fin 4 → V.Domain := Fin.cases ⟨Ω,back.1.1.output_mem_of_pairMember κj⟩
    (Fin.cases ⟨ω,back.1.1.output_mem_of_pairMember wj⟩ (Fin.cases ⟨P,pC⟩
      (Fin.cases ⟨J,back.1.1.output_mem_of_pairMember nj⟩ (fun i => Fin.elim0 i))))
  have rd : ∀ i, Rd_entry_d (v₀ i).val (w₀ i).val j := Fin.cases κj (Fin.cases wj (Fin.cases Pj
    (Fin.cases nj (fun i => Fin.elim0 i))))
  have o := co_cond_order_native_l Z trK small kK qK tK qK O
  have canon x := (ev x).trans (weak_ground_value_image_l wL wf Subtype.val (smem_full_l I small trK) x).symm
  have preserve := co_preparation_cut_collapse_l CM hw reg wχ hC small cut back
    (Q := ⟨Q,qK⟩) (T := ⟨T,tK⟩) (z := ⟨Q,qK⟩) (p := ⟨p,pk₀⟩)
    (Q' := ⟨Q',back.1.1.output_mem_of_pairMember qj⟩) (T' := ⟨T',back.1.1.output_mem_of_pairMember tj⟩)
    (z' := ⟨Q',back.1.1.output_mem_of_pairMember qj⟩) (p' := ⟨p',back.1.1.output_mem_of_pairMember pj⟩)
    v₀ w₀ qj tj qj pj rd rfl hΩ pow ns O' prep pQ' pne
    kK sepK powerK wL o gK pu
  obtain_dep ⟨wn,pair,height,J',nJ,tr⟩ := preserve.2 e ei ef canon
  obtain ⟨oldω,oldκ⟩ := mb_collapse_hartogs_l CM hw reg.isLimitOrdinal wχ hC hΩ cut small back wj κj kK
  let E := ext_structure_l (il_weak_names_l kK wL ⟨Q,qK⟩) (fun x => M.mem x.val U)
  have ext := ext_extensional_l (il_weak_names_l kK wL ⟨Q,qK⟩) (fun x => M.mem x.val U)
  let B := smdl_structure_l I (R := S) big.1.2.1
  let sub := trN K (map.1.1.input_mem_of_pairMember kC)
  let wB : _root_.WellFounded B.mem := Subrelation.wf
    (fun h => (smem_member_l I big.1 big.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  let F := ext_structure_l (il_weak_names_l kN wB ⟨Q,sub Q qK⟩) (fun x => M.mem x.val U)
  have extF := ext_extensional_l (il_weak_names_l kN wB ⟨Q,sub Q qK⟩) (fun x => M.mem x.val U)
  obtain_dep ⟨N₁,c₁,R₁,l,tr₁,li,lf,lr,lv,native₁,_⟩ := il_weak_extension_code_l Z (H := U) big trN wf kN ⟨Q,sub Q qK⟩
  have smallRange y : M.mem y (l D₀) ↔ ∃ x, l (k x) = y := (lf D₀ y).trans
    ⟨fun ⟨a,ha,ay⟩ => by obtain ⟨b,rfl⟩ := (range a).mp ha; exact ⟨b,ay⟩,
      fun ⟨b,by'⟩ => ⟨k b,(range _).mpr ⟨b,rfl⟩,by'⟩⟩
  have smallCount (count : M.CardinalLessOrEqual I K ω) : M.CardinalLessOrEqual I (l D₀) ω := by
    obtain_dep ⟨X,_,_,i,_,_,_,onto,value,_,size⟩ := il_weak_extension_code_l Z (H := U) small trK wf kK ⟨Q,qK⟩
    have equal (x : E.Domain) : i x = l (k x) := ground_map_injective_l M wf Z.1
      ((value x).symm.trans ((kv x).symm.trans (lv (k x))))
    have eq : X = l D₀ := Z.1.eq_of_same_members _ _ fun y =>
      (onto y).trans ((exists_congr fun x => by rw [equal x]).trans (smallRange y).symm)
    exact eq ▸ size ω (hw.isOrdinal kp) count
  obtain ⟨a₀⟩ := E.nonempty
  obtain_dep ⟨c₂,R₂,native₂,rel₂⟩ := smdl_membership_l I Z
    ⟨l (k a₀),(smallRange _).mpr ⟨a₀,rfl⟩⟩
  let small₁ : Smem_d I c₂ (l D₀) R₂ := ⟨native₂,rel₂⟩
  have root := (lr (l D₀)).mpr ⟨D₀,rfl⟩
  obtain ⟨sub₁,cut₁⟩ := smem_cut_l kp native₁ tr₁ root small₁
  have fix (a : L.Domain) : l (k (e a)) = a.val := ground_map_injective_l M wf Z.1
    ((lv (k (e a))).symm.trans ((kv (e a)).trans (ev a)))
  have oldIncluded : M.MemberSubset K (l D₀) := fun x hx =>
    (smallRange x).mpr ⟨e ⟨x,hx⟩,fix ⟨x,hx⟩⟩
  have originalHC (p₀ : M.Domain) (ps : M.mem p₀ (v 28)) (tr : M.TransitiveSet (v 28))
      (small : ∃ g, M.mem g K ∧ M.IsSetInjectionFromTo I g (v 28) ω) : Kh_counted_in_d (l D₀) ω p₀ := by
    obtain_dep ⟨g,gK,inj⟩ := small
    exact_pack ⟨v 28,oldIncluded _ (inside 28),g,oldIncluded _ gK,tr,ps,fn0_of_function_l kp inj.1,
      fun x _ y _ n _ xn yn => inj.2 x y n xn yn⟩
  let pB₀ : B.Domain := ⟨p,sub p pk₀⟩
  obtain_dep ⟨eB,evB,_,_⟩ := il_weak_ground_image_l kN sepN wB (U := fun x => M.mem x.val U) (gN.proper pB₀ pu).1 pu
  have groundFix (x : B.Domain) : l (eB x) = x.val := ground_map_injective_l M wf Z.1
    ((lv (eB x)).symm.trans ((evB x).trans (weak_ground_value_image_l wB wf Subtype.val (smem_full_l I big trN) x)))
  have groundIncluded : M.MemberSubset N N₁ := by
    intro x h
    let y : B.Domain := ⟨x,h⟩
    have eq : l (eB y) = x := groundFix y
    exact eq ▸ (lr (l (eB y))).mpr ⟨eB y,rfl⟩
  let F' := smdl_structure_l I (R := R₁) native₁.1.2.1
  let E' := smdl_structure_l I (R := R₂) small₁.1.2.1
  have h₁ x := (lr (l x)).mpr ⟨x,rfl⟩
  have h₂ x := (smallRange (l (k x))).mpr ⟨x,rfl⟩
  let l₁ (x : F.Domain) : F'.Domain := ⟨l x,h₁ x⟩
  let l₂ (x : E.Domain) : E'.Domain := ⟨l (k x),h₂ x⟩
  have onto₁ : Function.Surjective l₁ := fun x => by
    obtain_dep ⟨a,ax⟩ := (lr x.val).mp x.property
    exact ⟨a,Subtype.ext ax⟩
  have onto₂ : Function.Surjective l₂ := fun x => by
    obtain_dep ⟨a,ax⟩ := (smallRange x.val).mp x.property
    exact ⟨a,Subtype.ext ax⟩
  have mem₁ x y : F.mem x y ↔ F'.mem (l₁ x) (l₁ y) := (image_member_l l li lf).symm.trans
    (smem_member_l I native₁.1 native₁.2 (l₁ x) (l₁ y)).symm
  have mem₂ x y : E.mem x y ↔ E'.mem (l₂ x) (l₂ y) := (image_member_l k ki kf).symm.trans
    ((image_member_l l li lf).symm.trans (smem_member_l I small₁.1 small₁.2 (l₂ x) (l₂ y)).symm)
  have truth₁ {n} (φ : Formula 1 n) (ρ : Env F n) := formula_image_l l₁ onto₁ mem₁ φ ρ
  have truth₂ {n} (φ : Formula 1 n) (ρ : Env E n) := formula_image_l l₂ onto₂ mem₂ φ ρ
  have ext₁ := smem_ext_l I native₁.1 native₁.2 tr₁ Z.1
  have tr₂ := image_transitive_l l lf trD
  have ext₂ := smem_ext_l I small₁.1 small₁.2 tr₂ Z.1
  have powers : ∀ a : E.Domain, ∃ P, E.IsPowerSetOf P a :=
    co_weak_extension_power_l kK sepK powerK wL (b := ⟨p,pk₀⟩) o gK pu
  have common (a : E.Domain) : ∃ P, E.IsPowerSetOf P a ∧ F.IsPowerSetOf (k P) (k a) := by
    obtain_dep ⟨P,hP⟩ := powers a
    exact ⟨P,hP,co_common_power_l k ki kf hP (cover a)⟩
  have empty : ∃ t, Name_d L ⟨Q,qK⟩ t := by
    obtain_dep ⟨t,ht⟩ := KP.exists_empty kK
    exact ⟨t,name_empty_l L (KP.exists_pair kK) ⟨Q,qK⟩ t ht⟩
  have union (a : E.Domain) : ∃ b, E.IsUnionOf b a := val_union_l kK sepK wL (ground_setlike_l L) empty gK a
  have graphs (a b : E.Domain) (G : F.Domain) (fn : Fn0_d (k a) (k b) G) : ∃ f, k f = G :=
    co_bounded_representatives_l k ki kf cover pair union powers a b G fn
  have gi : Function.Injective (fun x : L.Domain => x.val) := fun _ _ h => Subtype.ext h
  have gf := smem_full_l I small trK
  have wo := il_aux_omega_image_l kK wL Z.1 Subtype.val gi gf oldω
  have wOld : v 1 = ω := Z.1.eq_of_same_members _ _ fun x => ⟨wo.2 ω hw.1 x,hw.2 _ wo.1 x⟩
  have ww : (l₁ (k (e (v₀ 1)))).val = ω := (fix (v₀ 1)).trans wOld
  have wN : M.mem ω N₁ := ww ▸ (l₁ (k (e (v₀ 1)))).property
  have sharedReals (x : M.Domain) (real : Fn0_d ω ω x) : M.mem x N₁ ↔ M.mem x (l D₀) := by
    refine ⟨?_,tr₁ (l D₀) root x⟩
    intro hx
    obtain ⟨b,rfl⟩ := (lr x).mp hx
    let a := e (v₀ 1)
    let ρ : Env F 2 := ⟨Fin.cases (k a) (fun _ => b),fun _ => b⟩
    let η := image_env_l l₁ ρ
    let ζ := image_env_l (M := F') (N := M) Subtype.val η
    let φ : Formula 1 2 := fn0_m (.bound 0) (.bound 0) (.bound 1)
    have actual : Fn0_d (l (k a)) (l (k a)) (l b) := by
      change Fn0_d (l₁ (k (e (v₀ 1)))).val (l₁ (k (e (v₀ 1)))).val (l b)
      simpa only [ww] using real
    have sat := (smem_delta_image_l I native₁ tr₁ (fn0_delta_l ..) η (φ := φ)).mpr
      ((fn0_sat_l Z.1 ζ ..).mpr actual)
    have fn : Fn0_d (k a) (k a) b := (fn0_sat_l extF ρ ..).mp ((truth₁ φ ρ).mpr sat)
    obtain_dep ⟨r,hr⟩ := graphs a a b fn
    exact (smallRange _).mpr ⟨r,congrArg l hr⟩
  have wω : F'.IsOmega ⟨ω,wN⟩ := by
    let ne : Nonempty {x // M.mem x N₁} := ⟨⟨ω,wN⟩⟩
    let ρ : Env (rt_model_l N₁ ne) 1 := ⟨fun _ => ⟨ω,wN⟩,fun _ => ⟨ω,wN⟩⟩
    exact (Formula.satisfies_isOmega_iff (⟨ρ.bound,ρ.free⟩ : Env F' 1) .newest).mp
      ((smem_formula_l I native₁ ne _ ρ).mp ((Formula.satisfies_isOmega_iff ρ .newest).mpr
        (rt_omega_l tr₁ ne Z.1 ⟨ω,wN⟩ hw)))
  let repEnv : Env F 2 := ⟨Fin.cases (k (e (v₀ 0))) (fun _ => D₀),fun _ => k (e (v₀ 0))⟩
  let kB : B.Domain := ⟨v 18,sub _ (inside 18)⟩
  have kc : (k (e (v₀ 0))).val = ground_map_l B wB kB :=
    ((kv (e (v₀ 0))).trans (ev (v₀ 0))).trans
      (weak_ground_value_image_l wB wf Subtype.val (smem_full_l I big trN) kB).symm
  have preparedRep {θ} (layer : H_d I θ H) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
      (qf : Rd_entry_d Q Q' f) (tf : Rd_entry_d T T' f) (kf₀ : Rd_entry_d (v 18) Ω f) :
      Formula.satisfies repEnv co_prepared_rep_m := by
    let qB : B.Domain := ⟨Q,sub Q qK⟩
    let tB : B.Domain := ⟨T,sub T tK⟩
    let pB : B.Domain := ⟨p,sub p pk₀⟩
    have oB : Cond_order_d B qB tB qB := co_cond_order_native_l Z trN big kN (sub Q qK) (sub T tK) (sub Q qK) O
    have Ωχ := Prep.h_ordinal_lt_of_mem_l CM reg.isCardinal hC hΩ.1 (back.1.1.output_mem_of_pairMember κj)
    exact co_prepared_rep_collapse_l CM hw lim wθ layer reg wχ Ωχ hC big outer map
      (Q := qB) (R := tB) (z := qB) (b := pB) (k := kB) qf tf qf kC kf₀ O'
      (back.1.1.output_mem_of_pairMember qj) tn kN sepN wB oB gN pu (k (e (v₀ 0))) D₀ kc tD
  have coverTheory {θ} (layer : H_d I θ H) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
      (qf : Rd_entry_d Q Q' f) (tf : Rd_entry_d T T' f) (kf₀ : Rd_entry_d (v 18) Ω f) :
      Kh_cover_closed_d N₁ ω (l D₀) := by
    let ρ := image_env_l l₁ repEnv
    have native := (truth₁ _ repEnv).mp (preparedRep layer lim wθ qf tf kf₀)
    obtain_dep ⟨w,hh⟩ := (Formula.satisfies_exists_iff ..).mp ((Formula.satisfies_conj_iff ..).mp native).2
    obtain_dep ⟨ow,hh⟩ := (Formula.satisfies_conj_iff ..).mp hh
    have hw' := (Formula.satisfies_isOmega_iff (ρ.push w) .newest).mp ow
    have eq : w = (⟨ω,wN⟩ : F'.Domain) := ext₁.eq_of_same_members _ _ fun x =>
      ⟨hw'.2 _ wω.1 x,wω.2 _ hw'.1 x⟩
    have cw : w.val = ω := congrArg Subtype.val eq
    have h : Kh_cover_closed_d N₁ w.val (l D₀) :=
      (kh_cover_closed_model_l Z native₁ tr₁ (ρ.push w) .newest (.bound 2)).mp hh
    exact cw ▸ h
  have largeTheory {μ σ θ} (layer : H_d I θ H) (strong : M.IsStrongLimitCardinal I θ)
      (cf : M.IsCofinality I σ θ) (μσ : M.mem μ σ) (kσ : M.mem Ω σ) (size : M.CardinalLessOrEqual I Q' μ)
      (qf : Rd_entry_d Q Q' f) (tf : Rd_entry_d T T' f) (kf₀ : Rd_entry_d (v 18) Ω f) :
      ∃ kF : F.Models KP, F.IsOmega (k (e (v₀ 1))) ∧
        F.IsHartogsNumber (kp_pair_l kF) (k (e (v₀ 0))) (k (e (v₀ 1))) ∧
        Mh_sigma1_replacement_d F ∧ Sep_schema_d F ∧ (∀ A, ∃ P, F.IsPowerSetOf P A) ∧
        Mb_branch_schema_d F (k (e (v₀ 0))) ∧
        F'.Models Il_source_axiom_d ∧ F'.SatisfiesSentence mh_branch_rank_s ∧
        (E'.Models Il_cut_axiom_d ∧ (∀ s, Il_regular_sentence_d.{u} s → E'.SatisfiesSentence s)) ∧
        Sc_uniform_d I ω N₁ R₁ (l₁ (k (e (v₀ 0)))).val ∧
        (∃ B, M.mem B (l D₀) ∧ ∀ x, M.mem x B ↔ M.mem x N₁ ∧ Fn0_d ω ω x) ∧
        (∀ P T F, M.mem P N₁ → M.mem T N₁ → Fseq_space_d I ω P F → Tree_d F T →
          ∃ B, M.mem B (l D₀) ∧ ∀ x,
            (M.mem x B ↔ M.mem x (l D₀) ∧ Tp_projection_d I ω ω P F T x) ∧
            (M.mem x N₁ → Tp_projection_d I ω ω P F T x → ∃ g, M.mem g N₁ ∧ Mh_branch_d ω P T x g)) ∧
        ∃ P : E.Domain, E.IsPowerSetOf P (e (v₀ 0)) ∧ Il_budget_d (k (e (v₀ 0))) D₀ (k P) ∧
          Il_budget_d (l₁ (k (e (v₀ 0)))) (l₁ D₀) (l₁ (k P)) := by
    obtain_dep ⟨p'',pf⟩ := (map.1.1.2.1 p).mp (sub p pk₀)
    have pQ'' := (map.member_l I Z hw big outer pf qf).mp pq
    have ne : p'' ≠ Q' := fun h => KP.mem_irrefl_d kp Q' (h ▸ pQ'')
    obtain_dep ⟨id,idf⟩ := ZF.exists_identityBijection Z I ω
    have wΩ := (hΩ.2 ω (hw.isOrdinal kp)).mpr ⟨id,idf.1⟩
    have wσ := cf.isCardinal.1.transitive Ω kσ ω wΩ
    let qB : B.Domain := ⟨Q,sub Q qK⟩
    let tB : B.Domain := ⟨T,sub T tK⟩
    let pB : B.Domain := ⟨p,sub p pk₀⟩
    let qH := (⟨Q',map.1.1.output_mem_of_pairMember qf⟩ : (smdl_structure_l I (R := D) outer.1.2.1).Domain)
    let tH := (⟨T',map.1.1.output_mem_of_pairMember tf⟩ : (smdl_structure_l I (R := D) outer.1.2.1).Domain)
    let pH := (⟨p'',map.1.1.output_mem_of_pairMember pf⟩ : (smdl_structure_l I (R := D) outer.1.2.1).Domain)
    let kH := (⟨Ω,map.1.1.output_mem_of_pairMember kf₀⟩ : (smdl_structure_l I (R := D) outer.1.2.1).Domain)
    have oB : Cond_order_d B qB tB qB := co_cond_order_native_l Z trN big kN (sub Q qK) (sub T tK) (sub Q qK) O
    obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
    have lim := cof.isLimitOrdinal
    have wθ := (cf.minimal (lim.hasCofinalOrdinalSequence_self Z I)).elim (fun eq => eq ▸ wσ)
      (fun lt => lim.1.transitive σ lt ω wσ)
    have fn := (co_prepared_representatives_sat_l extF repEnv (.bound 0) (.bound 1)).mp
      ((Formula.satisfies_conj_iff ..).mp (preparedRep layer lim wθ qf tf kf₀)).1
    obtain_dep ⟨P,pE,pF⟩ := common (e (v₀ 0))
    have budget : Il_budget_d (k (e (v₀ 0))) D₀ (k P) := by
      refine_pack ⟨trD,(range _).mpr ⟨e (v₀ 0),rfl⟩,(range _).mpr ⟨P,rfl⟩,pF,?_,fn⟩
      intro A ad X sub
      obtain ⟨a,rfl⟩ := (range A).mp ad
      obtain_dep ⟨x,e⟩ := cover a X sub
      exact (range X).mpr ⟨x,e⟩
    have native := co_large_slice_theory_collapse_l CM hw wσ μσ strong cf layer big outer map
      (Q := qB) (R := tB) (z := qB) (b := pB) (Q' := qH) (R' := tH) (z' := qH) (b' := pH)
      qf tf qf pf O' pQ'' ne size kN sepN wB oB gN pu
    have localSat := co_preparation_iteration_local_l CM hw wσ μσ strong cf layer big outer map
      (Q := qB) (R := tB) (z := qB) (b := pB) (Q' := qH) (R' := tH) (z' := qH) (b' := pH)
      qf tf qf pf O' pQ'' ne size kN sepN wB oB gN pu
    let σF : Env F 0 := ⟨Fin.elim0,fun _ => D₀⟩
    have send (s : Sentence) (sat : F.SatisfiesSentence s) : F'.SatisfiesSentence s := by
      refine (Structure.satisfiesSentence_iff F' s).mpr fun g => ?_
      have val := (truth₁ s.formula σF).mp ((Structure.satisfiesSentence_iff F s).mp sat σF.free)
      exact (Formula.closed_env_l s.formula s.freeClosed (funext fun i => Fin.elim0 i)).mp val
    have semantic (s : Sentence) (valid : Co_large_sentence_d.{u} s) : F'.SatisfiesSentence s :=
      send s (co_large_slice_sentence_collapse_l CM hw wσ μσ strong cf layer big outer map
        (Q := qB) (R := tB) (z := qB) (b := pB) (Q' := qH) (R' := tH) (z' := qH) (b' := pH)
        qf tf qf pf O' pQ'' ne size kN sepN wB oB gN pu s valid)
    have source : F'.Models Il_source_axiom_d := by
      refine ⟨ext₁,fun s hs => ?_⟩
      cases hs with
      | kp_axiom s hs => exact send s (native.1.2 s hs)
      | sep φ =>
        refine send _ ((Structure.satisfiesSentence_iff F _).mpr fun g => ?_)
        exact (Formula.satisfies_forallClosure_iff g (Axioms.Schema.separationCore φ)).mpr fun v =>
          (Axioms.Schema.separation_sat_iff_d ⟨v,g⟩ φ).mpr (native.2.2.1 φ ⟨v,g⟩)
      | local_axiom => exact send _ localSat
      | power => exact semantic _ (fun E CE _ _ _ hω wa lim strong layer ny =>
          (co_large_native_theory_l E CE hω wa lim strong layer ny).2.2.2)
      | algebra => exact semantic _ co_large_algebra_valid_l
      | section_axiom s hs => exact semantic _ (co_section_valid_l s (co_regular_axiom_l s hs))
    have regularTheory (s : Sentence) (hs : Il_regular_sentence_d.{u} s) : E'.SatisfiesSentence s := by
      have sat := co_small_sentence_collapse_l CM hw lim wθ layer reg wχ hC big outer map
        (Q := qB) (R := tB) (z := qB) (b := pB) (t := t₀) qf tf qf kC O'
        (back.1.1.output_mem_of_pairMember qj) tn kN sepN wB oB gN pu D₀ tD s hs
      let ρ : Env F 1 := ⟨fun _ => D₀,fun _ => D₀⟩
      let η := image_env_l l₁ ρ
      let ζ := image_env_l (M := F') (N := M) Subtype.val η
      have read : Formula.satisfies ζ (co_small_sentence_m s) :=
        (smem_delta_image_l I native₁ tr₁ (lr_rel_delta_l ..) η).mp ((truth₁ _ ρ).mp sat)
      obtain_dep ⟨x,hx⟩ := small₁.1.2.1
      let nD : Nonempty {y // M.mem y (l D₀)} := ⟨⟨x,hx⟩⟩
      refine (Structure.satisfiesSentence_iff E' s).mpr fun g => ?_
      let τ : Env (rt_model_l (l D₀) nD) 0 := ⟨Fin.elim0,g⟩
      exact (smem_formula_l I small₁ nD s.formula τ).mp
        ((sc_relative_sat_l (image_transitive_l l lf trD) nD s.formula s.freeClosed τ ζ
          .newest Fin.elim0 rfl (fun i => Fin.elim0 i)).mp read)
    have smallTheory : E'.Models Il_cut_axiom_d := ⟨ext₂,fun s hs => regularTheory s (co_regular_axiom_l s hs)⟩
    have reals : ∃ B, M.mem B (l D₀) ∧ ∀ x, M.mem x B ↔ M.mem x N₁ ∧ Fn0_d ω ω x := by
      let w := e (v₀ 1)
      have wD : M.mem ω (l D₀) := by
        have eq : (l₂ w).val = ω := ww
        exact eq ▸ (l₂ w).property
      have ax := (Structure.satisfiesSentence_iff E' ⟨sc_algebra_m,sc_algebra_closed_l⟩).mp
        (smallTheory.2 _ .algebra)
      have alg : Sc_algebra_d (l D₀) := (sc_algebra_mem_l I kp small₁ tr₂).mp fun _ τ =>
        (Formula.closed_env_l sc_algebra_m sc_algebra_closed_l (funext fun i => Fin.elim0 i)).mp (ax τ.free)
      obtain_dep ⟨Y,yD,prod⟩ := alg.product ω ω wD wD
      obtain ⟨a,rfl⟩ := (smallRange Y).mp yD
      obtain_dep ⟨V,_,pV⟩ := common a
      let body : UnarySchema 1 := {
        code := closedₛ[fn0_m_freeClosed _ _ _ rfl rfl rfl] fn0_m (.bound 1) (.bound 1) .newest }
      let ξ : Env F 1 := ⟨fun _ => k w,fun _ => k w⟩
      obtain_dep ⟨B,hB⟩ := native.2.2.1 body ξ (k V)
      obtain_dep ⟨b,hb⟩ := cover V B (fun x h => ((hB x).mp h).1)
      have read (x : F.Domain) : body.denote ξ x ↔ Fn0_d ω ω (l x) := by
        let η := image_env_l l₁ (ξ.push x)
        let ζ := image_env_l (M := F') (N := M) Subtype.val η
        apply (UnarySchema.read_open _ _ ξ x).trans
        apply (truth₁ (fn0_m (.bound 1) (.bound 1) .newest) (ξ.push x)).trans
        apply (smem_delta_image_l I native₁ tr₁ (fn0_delta_l (.bound 1) (.bound 1) .newest) η).trans
        have val : Formula.satisfies ζ (fn0_m (.bound 1) (.bound 1) .newest) ↔
            Fn0_d (l₁ (k (e (v₀ 1)))).val (l₁ (k (e (v₀ 1)))).val (l x) :=
          fn0_sat_l Z.1 ζ (.bound 1) (.bound 1) .newest
        simpa only [ww] using val
      refine ⟨l B,(smallRange _).mpr ⟨b,congrArg l hb⟩,fun x => ?_⟩
      constructor
      · intro h
        obtain ⟨r,rB,rfl⟩ := (lf B x).mp h
        exact ⟨h₁ r,(read r).mp ((hB r).mp rB).2⟩
      · rintro ⟨xN,real⟩
        obtain ⟨r,rfl⟩ := (lr x).mp xN
        have sub : M.MemberSubset (l r) (l (k a)) := fun q h => (prod q).mpr (real.1 q h)
        have rV := (pV r).mpr ((image_subset_iff_l l li lf).mp sub)
        exact (lf B (l r)).mpr ⟨r,(hB r).mpr ⟨rV,(read r).mpr real⟩,rfl⟩
    have internal_projection (A T : M.Domain) (aN : M.mem A N₁) (tN : M.mem T N₁) :
        ∃ B, M.mem B (l D₀) ∧
          ∀ x, M.mem x B ↔ M.mem x N₁ ∧ ∃ g, M.mem g N₁ ∧ Mh_branch_d ω A T x g := by
      obtain_dep ⟨R,rD,hR⟩ := reals
      obtain ⟨a,rfl⟩ := (smallRange R).mp rD
      obtain ⟨p,rfl⟩ := (lr A).mp aN
      obtain ⟨t,rfl⟩ := (lr T).mp tN
      let φ : UnarySchema 3 := {
        code := closedₛ[mh_projection_closed_l _ _ _ _ rfl rfl rfl rfl] mh_projection_m (.bound 1) (.bound 2) (.bound 3) .newest }
      let ρ : Env F 3 := ⟨fun i => [k (e (v₀ 1)),p,t].get i,fun _ => t⟩
      obtain_dep ⟨B,hB⟩ := native.2.2.1 φ ρ (k a)
      obtain_dep ⟨b,hb⟩ := cover a B (fun x h => ((hB x).mp h).1)
      have read (x : F.Domain) : φ.denote ρ x ↔ ∃ g, M.mem g N₁ ∧ Mh_branch_d ω (l p) (l t) (l x) g := by
        let η := image_env_l l₁ (ρ.push x)
        apply (UnarySchema.read_open _ _ ρ x).trans
        apply (truth₁ (mh_projection_m (.bound 1) (.bound 2) (.bound 3) .newest) (ρ.push x)).trans
        have h : Formula.satisfies η (mh_projection_m (.bound 1) (.bound 2) (.bound 3) .newest) ↔
            ∃ g, M.mem g N₁ ∧ Mh_branch_d (l₁ (k (e (v₀ 1)))).val (l p) (l t) (l x) g :=
          mh_projection_model_l Z native₁ tr₁ η (.bound 1) (.bound 2) (.bound 3) .newest
        simpa only [ww] using h
      refine ⟨l B,(smallRange _).mpr ⟨b,congrArg l hb⟩,fun x => ⟨?_,?_⟩⟩
      · intro h
        obtain ⟨r,rB,rfl⟩ := (lf B x).mp h
        exact ⟨h₁ r,(read r).mp ((hB r).mp rB).2⟩
      · rintro ⟨xN,g,gN,hg⟩
        obtain ⟨r,rfl⟩ := (lr x).mp xN
        have rR := (hR (l r)).mpr ⟨xN,hg.2.1⟩
        have m := (image_member_l l li lf).mp rR
        exact (lf B (l r)).mpr ⟨r,(hB r).mpr ⟨m,(read r).mpr ⟨g,gN,hg⟩⟩,rfl⟩
    have rankSat : F'.SatisfiesSentence mh_branch_rank_s := semantic _ (fun E CE _ _ _ hω wa lim strong layer ne =>
      mh_branch_rank_valid_l (ZFC.models_zf_l CE) CE hω wa lim strong.1 layer ne)
    obtain_dep ⟨_,weak,_,_,_,_⟩ := il_source_theory_l Z wf hw native₁ tr₁ source
    have projections (P T F : M.Domain) (pN : M.mem P N₁) (tN : M.mem T N₁)
        (space : Fseq_space_d I ω P F) (tree : Tree_d F T) :
        ∃ B, M.mem B (l D₀) ∧ ∀ x,
          (M.mem x B ↔ M.mem x (l D₀) ∧ Tp_projection_d I ω ω P F T x) ∧
          (M.mem x N₁ → Tp_projection_d I ω ω P F T x → ∃ g, M.mem g N₁ ∧ Mh_branch_d ω P T x g) := by
      obtain_dep ⟨B,bD,read⟩ := internal_projection P T pN tN
      refine ⟨B,bD,fun x => ?_⟩
      have capture (xN : M.mem x N₁) :=
        mh_projection_rank_capture_l Z native₁ tr₁ hw weak.sep rankSat wN pN tN xN space tree
      refine ⟨(read x).trans ⟨?_,?_⟩,capture⟩
      · rintro ⟨xN,g,_,hg⟩
        exact ⟨(sharedReals x hg.2.1).mp xN,⟨g,(mh_branch_iff_l Z hw space).mp hg⟩⟩
      · rintro ⟨xD,proj⟩
        have xN := tr₁ (l D₀) root x xD
        exact ⟨xN,capture xN proj⟩
    have wk : L.mem (v₀ 1) (v₀ 0) := (smem_member_l I small.1 small.2 _ _).mpr
      ((back.member_l I Z hw small cut wj κj).mpr wΩ)
    obtain_dep ⟨PP,pPP⟩ := powerK (v₀ 2)
    obtain_dep ⟨wF,hF⟩ := co_prepared_hartogs_image_l kK wL native.1 native.2.2.1 ext pair e ei ef k ki kf
      oldω (oldκ.1.transitive _ wk) preserve.1.1 pPP (cover (e PP)) height
    have br : Mb_branch_schema_d F (eB kB) := co_large_slice_branch_collapse_l CM hw wσ μσ strong cf layer big outer map
      (Q := qB) (R := tB) (z := qB) (b := pB) (κ := kB) (Q' := qH) (R' := tH) (z' := qH) (b' := pH) (κ' := kH)
      qf tf qf pf kf₀ O' pQ'' ne size kσ kN sepN wB oB gN pu eB evB
    have same : eB kB = k (e (v₀ 0)) := Subtype.ext ((evB kB).trans kc.symm)
    have uSat {n} (φ : BinarySchema n) := co_large_uniform_collapse_l CM hw wσ μσ strong cf layer big outer map
      (Q := qB) (R := tB) (z := qB) (b := pB) (κ := kB) (Q' := qH) (R' := tH) (z' := qH) (b' := pH) (κ' := kH)
      qf tf qf pf kf₀ O' pQ'' ne size kσ kN sepN wB oB gN pu eB evB φ
    have u₁ : Sc_uniform_schema_d F' (l₁ (eB kB)) := co_large_uniform_decode_l ext₁ (l₁ (eB kB)) (l₁ (eB pB))
      (fun φ => (truth₁ _ (⟨fun _ => eB kB,fun _ => eB pB⟩ : Env F 1)).mp (uSat φ))
    have unif : Sc_uniform_d I ω N₁ R₁ (l₁ (k (e (v₀ 0)))).val :=
      sc_uniform_of_schema_l Z wf hw native₁ tr₁ (l₁ (k (e (v₀ 0)))).property (same ▸ u₁)
    let ρ : Env F 3 := ⟨fun i => [k (e (v₀ 0)),D₀,k P].get i,fun _ => D₀⟩
    have bd₁ := (il_budget_sat_l ext₁ (image_env_l l₁ ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((truth₁ _ ρ).mp ((il_budget_sat_l extF ρ (.bound 0) (.bound 1) (.bound 2)).mpr budget))
    exact_pack ⟨native.1,wF,hF,native.2.1,native.2.2.1,native.2.2.2,same ▸ br,
      source,rankSat,⟨smallTheory,regularTheory⟩,unif,reals,projections,P,pE,budget,bd₁⟩
  let v₁ : Fin 2 → L.Domain := Fin.cases (v₀ 1) (fun _ => v₀ 0)
  let w₁ : Fin 2 → V.Domain := Fin.cases (w₀ 1) (fun _ => w₀ 0)
  have edges (i) : Rd_entry_d (v₁ i).val (w₁ i).val j := Fin.cases wj (fun _ => κj) i
  have ma {η} (concrete : Co_levy_ma_order_d I ω Ω η Q' T') :
      Formula.satisfies (⟨Fin.cases (e (v₀ 1)) (fun _ => e (v₀ 0)),fun _ => e (v₀ 1)⟩ : Env E 2)
        co_prepared_ma_m := by
    have h := co_preparation_ma_collapse_l CM hw reg wχ hC small cut back
      (Q := ⟨Q,qK⟩) (T := ⟨T,tK⟩) (p := ⟨p,pk₀⟩)
      (Q' := ⟨Q',back.1.1.output_mem_of_pairMember qj⟩) (T' := ⟨T',back.1.1.output_mem_of_pairMember tj⟩)
      (p' := ⟨p',back.1.1.output_mem_of_pairMember pj⟩) v₁ w₁ qj tj pj edges rfl O' concrete pQ' pne
      kK sepK wL o gK pu e canon
    exact (Formula.closed_env_l _ co_prepared_ma_closed_l (funext (Fin.cases rfl (fun _ => rfl)))).mp h
  have precip {η} (wd : Woodin_d I η) (concrete : Co_levy_ma_order_d I ω Ω η Q' T')
      (budget : Co_precip_power_budget_d I Ω χ Q') :
      Id_precipitous_d (e (v₀ 1)) (e (v₀ 0)) J' ∧
        Id_precipitous_d (k (e (v₀ 1))) (k (e (v₀ 0))) (k J') ∧
        Id_precipitous_d (l₂ (e (v₀ 1))) (l₂ (e (v₀ 0))) (l₂ J') ∧
        Id_precipitous_d (l₁ (k (e (v₀ 1)))) (l₁ (k (e (v₀ 0)))) (l₁ (k J')) ∧
        Id_ideal_d (l₁ (k (e (v₀ 0)))) (l₁ (k J')) ∧ Id_nonprincipal_d (l₁ (k (e (v₀ 0)))) (l₁ (k J')) ∧
        Id_ideal_d (l₂ (e (v₀ 0))) (l₂ J') ∧ Id_nonprincipal_d (l₂ (e (v₀ 0))) (l₂ J') ∧
        Id_normal_d (l₂ (e (v₀ 0))) (l₂ J') := by
    have sat := co_preparation_precip_collapse_l CM hw reg wχ hC small cut back
      (Q := ⟨Q,qK⟩) (T := ⟨T,tK⟩) (p := ⟨p,pk₀⟩)
      (Q' := ⟨Q',back.1.1.output_mem_of_pairMember qj⟩) (T' := ⟨T',back.1.1.output_mem_of_pairMember tj⟩)
      (p' := ⟨p',back.1.1.output_mem_of_pairMember pj⟩) v₁ w₁ qj tj pj edges rfl hΩ.1 wd O' concrete
      budget pQ' pne kK sepK wL o gK pu e canon
    obtain_dep ⟨J₀,ns₀,ideal₀,points₀,normal₀,prec₀⟩ := (co_prepared_precip_formula_sat_l ext
      (⟨e ∘ v₁,fun _ => e (v₁ 0)⟩ : Env E 2) (.bound 0) (.bound 1)).mp sat
    have eq : J₀ = J' := ext.eq_of_same_members _ _ (fun A => (ns₀ A).trans (nJ A).symm)
    have smallPrec : Id_precipitous_d (e (v₀ 1)) (e (v₀ 0)) J' := eq ▸ prec₀
    have smallIdeal : Id_ideal_d (e (v₀ 0)) J' := eq ▸ ideal₀
    have smallPoints : Id_nonprincipal_d (e (v₀ 0)) J' := eq ▸ points₀
    have smallNormal : Id_normal_d (e (v₀ 0)) J' := eq ▸ normal₀
    obtain_dep ⟨P,_,pP⟩ := common (e (v₀ 0))
    obtain_dep ⟨PP,_,pPP⟩ := common P
    have trans := image_transitive_l k kf (image_transitive_l e ef oldκ.1.transitive)
    have sub : F.MemberSubset (k P) (k PP) := fun a ha => (pPP a).mpr fun x hx =>
      (pP x).mpr (trans x ((pP a).mp ha x hx))
    have largePrec := (il_precipitous_image_l ext pair extF k ki kf wn (j := J') pP sub
      (fun X h => (pPP X).mpr h) (graphs (e (v₀ 1)) PP)).mp smallPrec
    have ideal := (il_ideal_image_l k ki kf (κ := e (v₀ 0)) (J := J')
      (cover (e (v₀ 0)))).mp ⟨smallIdeal,smallPoints⟩
    let ρ : Env E 3 := ⟨fun i => [e (v₀ 1),e (v₀ 0),J'].get i,fun _ => J'⟩
    let η := image_env_l k ρ
    exact_pack ⟨smallPrec,largePrec,
      (id_precipitous_sat_l ext₂ (image_env_l l₂ ρ) (.bound 0) (.bound 1) (.bound 2)).mp
        ((truth₂ _ ρ).mp ((id_precipitous_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2)).mpr smallPrec)),
      (id_precipitous_sat_l ext₁ (image_env_l l₁ η) (.bound 0) (.bound 1) (.bound 2)).mp
        ((truth₁ _ η).mp ((id_precipitous_sat_l extF η (.bound 0) (.bound 1) (.bound 2)).mpr largePrec)),
      (id_ideal_sat_l (image_env_l l₁ η) (.bound 1) (.bound 2)).mp
        ((truth₁ _ η).mp ((id_ideal_sat_l η (.bound 1) (.bound 2)).mpr ideal.1)),
      (id_nonprincipal_sat_l ext₁ (image_env_l l₁ η) (.bound 1) (.bound 2)).mp
        ((truth₁ _ η).mp ((id_nonprincipal_sat_l extF η (.bound 1) (.bound 2)).mpr ideal.2)),
      (id_ideal_sat_l (image_env_l l₂ ρ) (.bound 1) (.bound 2)).mp
        ((truth₂ _ ρ).mp ((id_ideal_sat_l ρ (.bound 1) (.bound 2)).mpr smallIdeal)),
      (id_nonprincipal_sat_l ext₂ (image_env_l l₂ ρ) (.bound 1) (.bound 2)).mp
        ((truth₂ _ ρ).mp ((id_nonprincipal_sat_l ext ρ (.bound 1) (.bound 2)).mpr smallPoints)),
      (id_normal_sat_l ext₂ (image_env_l l₂ ρ) (.bound 1) (.bound 2)).mp
        ((truth₂ _ ρ).mp ((id_normal_sat_l ext ρ (.bound 1) (.bound 2)).mpr smallNormal))⟩
  have liftHistory {μ σ θ η} (layer : H_d I θ H) (strong : M.IsStrongLimitCardinal I θ)
      (cf : M.IsCofinality I σ θ) (μσ : M.mem μ σ) (kσ : M.mem Ω σ) (size : M.CardinalLessOrEqual I Q' μ)
      (qf : Rd_entry_d Q Q' f) (tf : Rd_entry_d T T' f) (kf₀ : Rd_entry_d (v 18) Ω f)
      (wd : Woodin_d I η) (concrete : Co_levy_ma_order_d I ω Ω η Q' T')
      (budget : Co_precip_power_budget_d I Ω χ Q') (tall : M.MemberSubset Ω N)
      {z α T₁ Q₁ G₁ H₁ : M.Domain} (hz : ∀ x, ¬ M.mem x z)
      (diag : It_diagram_d I ω α T₁ Q₁ G₁) (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T₁)
      (zd : Rd_entry_d z c₂ Q₁)
      (steps : Il_input_successors_d Z ω α Q₁ G₁ z (l₂ (e (v₀ 0))).val (l₂ J').val H₁)
      (limits : Il_input_limits_d Z α Q₁ G₁) :
      ∃ Q₂ G₂ A₂ F₂, Il_lifted_d Z ω z (l₂ (e (v₀ 0))).val (l₂ J').val H₁ c₁ (l D₀) (l D₀)
        (fun i : Fin 8 => [α,T₁,Q₁,G₁,Q₂,G₂,A₂,F₂].get i) ∧
        ∀ i, (i = Ω ∨ M.mem i Ω) →
          (∀ b Y S, Rd_entry_d i b Q₂ → ∀ row : Smdl_d I b Y S,
            WellFounded (smdl_structure_l I (R := S) row.2.1).mem) ∧
          (∀ b Y S, Rd_entry_d i b Q₁ → ∀ row : Smdl_d I b Y S,
            WellFounded (smdl_structure_l I (R := S) row.2.1).mem) := by
    obtain_dep ⟨_,_,hF,_,_,_,_,source,_,⟨smallAx,_⟩,uN,_,_,P,_,_,bd⟩ :=
      largeTheory layer strong cf μσ kσ size qf tf kf₀
    obtain_dep ⟨_,_,_,pr,ideal,points,_⟩ := precip wd concrete budget
    let κ₁ := l₁ (k (e (v₀ 0)))
    let J₁ := l₁ (k J')
    let w₁ := l₁ (k (e (v₀ 1)))
    have wEq : w₁ = (⟨ω,wN⟩ : F'.Domain) := Subtype.ext ww
    let ζ : Env F 1 := ⟨fun _ => k (e (v₀ 0)),fun _ => D₀⟩
    have oκ : F'.IsOrdinal κ₁ := (Formula.satisfies_isOrdinal_iff (image_env_l l₁ ζ) .newest).mp
      ((truth₁ _ ζ).mp ((Formula.satisfies_isOrdinal_iff ζ .newest).mpr hF.1))
    have ok : M.IsOrdinal κ₁.val := by
      change M.IsOrdinal (l (k (e (v₀ 0))))
      rw [fix]
      exact image_ordinal_l Subtype.val gi gf kK.1 (fun _ => KP.mem_minimal_exists_d kp) oldκ.1
    have th := il_cut_theory_l Z wf hw small₁ tr₂ smallAx
    have contains : M.MemberSubset Ω N₁ := fun x hx => groundIncluded x (tall x hx)
    exact il_small_history_wf_l CM wf hw native₁ tr₁ source wω κ₁ J₁ oκ ideal points (wEq ▸ pr)
      diag lin hz zd steps limits sub₁ root cut₁ (l₂ (e (v₀ 0))).property (l₂ J').property (h₁ (k P))
      th.1 th.2.1 (th.2.2 _ (l₂ (e (v₀ 0))).property ok) uN bd hΩ contains
  obtain_dep ⟨_,_,_,_,_,_,_,_,prior⟩ := last
  have precise := tr ⟨v 21,inside 21⟩ ⟨v 24,inside 24⟩ prior
  have oldIdeal : Co_ns_trace0_d (e (v₀ 3)) (e (v₀ 2)) (e (v₀ 3)) := co_ns_trace0_iff_l.mpr fun x =>
    ⟨fun hx => ⟨(image_subset_iff_l e ei ef).mpr preserve.1.2 x hx,hx⟩,And.right⟩
  have preservedIdeal := co_ns_trace0_iff_l.mp (tr (v₀ 2) (v₀ 3) oldIdeal)
  have oldTrace (x : M.Domain) (xK : M.mem x K) : M.mem x (l₂ J').val ↔ M.mem x (v 19) := by
    let y : L.Domain := ⟨x,xK⟩
    have input : (l₂ (e y)).val = x := fix y
    have left : E.mem (e y) J' ↔ M.mem x (l₂ J').val := by
      simpa only [input] using (mem₂ (e y) J').trans (smem_member_l I small₁.1 small₁.2 (l₂ (e y)) (l₂ J'))
    have right : E.mem (e y) (e (v₀ 3)) ↔ M.mem x (v 19) :=
      (image_member_l e ei ef).trans (smem_member_l I small.1 small.2 y (v₀ 3))
    refine left.symm.trans (Iff.trans ⟨fun hx => ?_,fun hx => ((preservedIdeal (e y)).mp hx).2⟩ right)
    have sub := (image_subset_iff_l e ei ef).mp (((nJ (e y)).mp hx).1)
    have yp := (image_member_l e ei ef).mpr ((preserve.1.1 y).mpr sub)
    exact (preservedIdeal (e y)).mpr ⟨yp,hx⟩
  have same : J' = J₁ := ext.eq_of_same_members _ _ (fun A => (nJ A).trans (n₁ A).symm)
  let ρ : Env E 3 := ⟨Fin.cases (e ⟨v 24,inside 24⟩) (Fin.cases (e ⟨v 21,inside 21⟩)
    (fun _ => J')),fun _ => J'⟩
  let φ : Formula 1 3 := co_ns_trace0_m (.bound 0) (.bound 1) (.bound 2)
  have large := (co_ns_trace0_sat_l (image_env_l k ρ) ..).mp
    ((delta0_image_l k ki kf (co_ns_trace0_delta_l ..) ρ (φ := φ)).mp ((co_ns_trace0_sat_l ρ ..).mpr precise))
  have actualTrace : Co_ns_trace0_d (v 24) (v 21) (l₂ J').val := by
    have moved := (truth₂ φ ρ).mp ((co_ns_trace0_sat_l ρ ..).mpr precise)
    have actual := (co_ns_trace0_sat_l (image_env_l (M := E') (N := M) Subtype.val (image_env_l l₂ ρ)) ..).mp
      ((smem_delta_image_l I small₁ tr₂ (co_ns_trace0_delta_l ..) (image_env_l l₂ ρ) (φ := φ)).mp moved)
    change Co_ns_trace0_d (l (k (e ⟨v 24,inside 24⟩))) (l (k (e ⟨v 21,inside 21⟩))) (l₂ J').val at actual
    rw [fix ⟨v 24,inside 24⟩,fix ⟨v 21,inside 21⟩] at actual
    exact actual
  have nativeHeight (kE : E'.Models KP) :
      E'.IsHartogsNumber (kp_pair_l kE) (l₂ (e ⟨v 18,inside 18⟩)) (l₂ (e ⟨v 1,inside 1⟩)) := by
    let ρ : Env E 2 := ⟨fun i => [e ⟨v 18,inside 18⟩,e ⟨v 1,inside 1⟩].get i,fun _ => J'⟩
    exact (hartogs_sat_l (kp_pair_l kE) ext₂ (image_env_l l₂ ρ) (.bound 0) (.bound 1)).mp
      ((truth₂ _ ρ).mp ((hartogs_sat_l (kpair_interpretation_l E ext pair) ext ρ (.bound 0) (.bound 1)).mpr height))
  have parameter (kE : E'.Models KP) {X R₀ x : M.Domain}
      (src : Smem_d I (v 25) X R₀) (kX : (smdl_structure_l I (R := R₀) src.1.2.1).Models KP)
      (map : Smap_d I ω (v 25) (v 20) X (v 21) (v 23))
      (trX : M.TransitiveSet X) (wX : M.mem ω X) (xX : M.mem x X)
      (kX₀ : M.mem (v 9) X) (aX : M.mem (v 26) X)
      (h : Co_parameter_witness_d kX ⟨ω,wX⟩ ⟨v 9,kX₀⟩ ⟨v 26,aX⟩ ⟨x,xX⟩) :
      ∃ xT : M.mem x (l D₀), Co_parameter_witness_d kE (l₂ (e ⟨v 1,inside 1⟩))
        (l₂ (e ⟨v 18,inside 18⟩)) (l₂ (e ⟨v 27,inside 27⟩)) ⟨x,xT⟩ := by
    obtain_dep ⟨_,_,_,row,_,kk,_,ab,_⟩ := history.2
    obtain_dep ⟨trEnd,mEnd⟩ := (co_member0_iff_l kp).mp row
    have yT := oldIncluded _ (inside 21)
    have ww := map.omega_l I Z hw trX trEnd src mEnd wX
    let wT : E'.Domain := ⟨ω,tr₂ _ yT _ (map.1.1.output_mem_of_pairMember ww)⟩
    let kT : E'.Domain := ⟨v 18,tr₂ _ yT _ (map.1.1.output_mem_of_pairMember kk)⟩
    let bT : E'.Domain := ⟨v 27,tr₂ _ yT _ (map.1.1.output_mem_of_pairMember ab)⟩
    have ew : l₂ (e ⟨v 1,inside 1⟩) = wT := Subtype.ext ((fix ⟨v 1,inside 1⟩).trans wOld)
    have ek : l₂ (e ⟨v 18,inside 18⟩) = kT := Subtype.ext (fix ⟨v 18,inside 18⟩)
    have eb : l₂ (e ⟨v 27,inside 27⟩) = bT := Subtype.ext (fix ⟨v 27,inside 27⟩)
    rw [ew,ek,eb]
    obtain_dep ⟨hx,up⟩ := co_parameter_stage_l Z hw wX xX trX trEnd tr₂ src mEnd small₁ kX kE map kk ab yT h
    have height := nativeHeight kE
    rw [ew,ek] at height
    exact ⟨hx,up height⟩
  have nJF : Ns_ideal_d (k (e (v₀ 0))) (k J') := same.symm ▸ n₂
  let η : Env E 2 := ⟨fun i => [e (v₀ 0),J'].get i,fun _ => J'⟩
  let ζ := image_env_l k η
  have nJ₂ := (ns_ideal_sat_l (image_env_l l₂ η) (.bound 0) (.bound 1)).mp
    ((truth₂ _ η).mp ((ns_ideal_sat_l η (.bound 0) (.bound 1)).mpr nJ))
  have nJ₁ := (ns_ideal_sat_l (image_env_l l₁ ζ) (.bound 0) (.bound 1)).mp
    ((truth₁ _ ζ).mp ((ns_ideal_sat_l ζ (.bound 0) (.bound 1)).mpr nJF))
  let ξ : Env E 1 := ⟨fun _ => e ⟨v 1,inside 1⟩,fun _ => e ⟨v 1,inside 1⟩⟩
  have nativeOmega := (Formula.satisfies_isOmega_iff (image_env_l l₂ ξ) .newest).mp
    ((truth₂ _ ξ).mp ((Formula.satisfies_isOmega_iff ξ .newest).mpr wn))
  refine_pack ⟨oldω,oldκ,e,k,ei,ef,ki,kf,ev,kv,cover,common,graphs,t₀,D₀,tn,tD,trD,range,
    N₁,c₁,R₁,c₂,R₂,l,native₁,small₁,h₁,h₂,tr₁,tr₂,groundIncluded,root,sub₁,cut₁,li,lf,lr,smallRange,fix,
    oldIncluded,smallCount,originalHC,truth₁,truth₂,tuple,tuple',h,h',wn,nativeOmega,wN,sharedReals,coverTheory,largeTheory,
    fun concrete => ⟨ma concrete,(truth₂ _ _).mp (ma concrete)⟩,
    fun kE => ⟨nativeHeight kE,parameter kE⟩,pair,height,J',nJ,nJF,nJ₂,nJ₁,precise,large,actualTrace,oldTrace,precip,?_⟩
  intro μ σ θ η layer strong cf μσ kσ size qf tf kf₀ wd concrete budget tall z hz
  have run := @liftHistory μ σ θ η layer strong cf μσ kσ size qf tf kf₀ wd concrete budget tall z
  refine ⟨?_,?_⟩
  · intro α T₁ Q₁ G₁ H₁ bound diag lin zd steps limits i b Y S ib row
    obtain_dep ⟨_,_,_,_,_,good⟩ := run hz diag lin zd steps limits
    exact (good i (bound i ((diag.model_domain i).mpr ⟨b,ib⟩))).2 b Y S ib row
  · intro α T₁ Q₁ G₁ H₁ bound diag lin zd steps limits
    obtain_dep ⟨Q₂,G₂,A₂,F₂,lift,good⟩ := run hz diag lin zd steps limits
    exact_pack ⟨Q₂,G₂,A₂,F₂,lift,fun i b Y S ib row =>
      (good i (bound i ((lift.1.model_domain i).mpr ⟨b,ib⟩))).1 b Y S ib row⟩

end YesMetaZFC.SetTheory.Pmax
