import YesMetaZFC.SetTheory.Pmax.Condition.FamilyPrepared
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative
import YesMetaZFC.SetTheory.Stationary.CountableSharpTemplateTrees
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.Card.Properties.StrongLimitCover

/-! # 从总 Woodin 极限选择准备片段和同池参数树族 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 小壳的实际幂集预算与用于扩壳的原可数树族。
    测度在同一个 β 上完备，且实际枚举的小壳和实数集都在 β 以下。 -/
structure Co_family_budget_d (ω Ω Λ A : M.Domain) where
  η : M.Domain
  χ : M.Domain
  β : M.Domain
  C : M.Domain
  c : M.Domain
  R : M.Domain
  power : M.Domain
  B : M.Domain
  P : M.Domain
  Q : M.Domain
  F : M.Domain
  W : M.Domain
  U : M.Domain
  Tpos : M.Domain
  Tneg : M.Domain
  Te : M.Domain
  Se : M.Domain
  E : M.Domain
  Fω : M.Domain
  Jω : M.Domain
  woodin : Woodin_d I η
  omega_lt : M.mem ω χ
  first_lt : M.mem Ω χ
  prepare_lt : M.mem η χ
  measure_lt : M.mem χ β
  bound : M.mem β Λ
  regular : M.IsRegularCardinal I χ
  strong : M.IsStrongLimitCardinal I χ
  layer : H_d I χ C
  parameter_mem : M.mem A C
  test_mem : M.mem E C
  source : Smem_d I c C R
  enumerate : M.CardinalLessOrEqual I C χ
  infinite : M.IsInfiniteCardinal I ω χ
  pow : M.IsPowerSetOf power η
  pow_size : M.CardinalLess I power χ
  baire : Baire_d I ω B
  real_size : M.CardinalLessOrEqual I B χ
  pair : M.IsCartesianProduct I Q ω P
  words : Fseq_space_d I ω Q F
  real_words : Fseq_space_d I ω ω Fω
  count_words : M.CardinalLessOrEqual I Fω ω
  n_pair : Npair_d I ω Jω
  nonanalytic : ¬ An_d I ω Fω B Jω E
  count_trees : M.CardinalLessOrEqual I W ω
  count_measures : M.CardinalLessOrEqual I U ω
  pool : Rq_complete_pool_d ω P β U
  tree : ∀ T, M.mem T W → Tree_d F T
  represent : ∀ T, M.mem T W → ∀ x, Tp_projection_d I ω ω Q F T x → Td_measured_projection_d ω P Q T U x
  pos : M.mem Tpos W
  neg : M.mem Tneg W
  test : M.mem Te W
  test_neg : M.mem Se W
  pos_eq : ∀ x, M.mem x A ↔ Tp_projection_d I ω ω Q F Tpos x
  test_eq : ∀ x, M.mem x E ↔ Tp_projection_d I ω ω Q F Te x
  complement : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F Tpos x ↔ ¬ Tp_projection_d I ω ω Q F Tneg x)
  test_complement : ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F Te x ↔ ¬ Tp_projection_d I ω ω Q F Se x)
  templates : ∀ n (φ : Rt_form_m n), ∃ T S, M.mem T W ∧ M.mem S W ∧
    (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F T x ↔ ¬ Tp_projection_d I ω ω Q F S x)) ∧
    Kq_template_d I ω A B Q F T φ
  test_templates : ∀ n (φ : Rt_form_m n), ∃ T S, M.mem T W ∧ M.mem S W ∧
    (∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω Q F T x ↔ ¬ Tp_projection_d I ω ω Q F S x)) ∧
    Kq_template_d I ω E B Q F T φ

/-- 检验谓词用与原参数完全相同的准备片段、树族和完备测度池。 -/
noncomputable def Co_family_budget_d.test_budget_l {ω Ω Λ A : M.Domain} (d : Co_family_budget_d CM ω Ω Λ A) :
    Co_family_budget_d CM ω Ω Λ d.E :=
  { d with
    Tpos := d.Te
    Tneg := d.Se
    parameter_mem := d.test_mem
    pos := d.test
    neg := d.test_neg
    pos_eq := d.test_eq
    complement := d.test_complement
    templates := d.test_templates }

/-- 在指定地面界以上选择准备 Woodin 与小片段，再用更高的共同完备度构造原树族。 -/
theorem co_family_budget_above_l {ω Ω Λ m B₀ K₀ A ξ : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (ξΛ : M.mem ξ Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀) :
    ∃ d : Co_family_budget_d CM ω Ω Λ A, M.mem ξ d.η := by
  obtain_dep ⟨η,ηΛ,ξη,wdη⟩ := cof ξ ξΛ
  obtain_dep ⟨χ,χΛ,ηχ,wdχ⟩ := cof η ηΛ
  obtain_dep ⟨ζ,ζΛ,χζ,wdζ⟩ := cof χ χΛ
  obtain_dep ⟨δ,δΛ,ζδ,wdδ⟩ := cof ζ ζΛ
  obtain_dep ⟨s,o,κ,seq,empty,row,δκ,upper⟩ := wd_bounded_sequence_l I Z hw hΛ δΛ cof
  obtain_dep ⟨wχ,reg,strong,_,_,Ωχ⟩ := Prep.woodin_inaccessible_above_omega1_l CM hw hΩ wdχ
  obtain ⟨β,hβ⟩ := ZF.exists_hartogsNumber Z I χ
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I χ
  have χβ := (hβ.2 χ reg.isCardinal.1).mpr ⟨id,ii.1⟩
  obtain ⟨Pχ,powχ⟩ := ZF.exists_powerSet Z χ
  have zeta := wdζ
  obtain_dep ⟨_,_,_,_,regζ,strongζ,_,_⟩ := zeta
  obtain_dep ⟨ν,νζ,f,ff⟩ := ZF.ordinal_small_bound_l I Z regζ.isCardinal.1 (strongζ.2 χ χζ Pχ powχ)
  have oν := regζ.isCardinal.1.mem νζ
  have βζ : M.mem β ζ := by
    rcases oν.trichotomy Z.1 hβ.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp ν β) with eq | lt | gt
    · exact (Z.1.eq_of_same_members _ _ eq) ▸ νζ
    · obtain_dep ⟨g,gg⟩ := (hβ.2 ν oν).mp lt
      exact ((ZF.cardinalLess_powerSet Z I powχ).2 (ZF.equinumerous_of_cardinalLessOrEqual Z I
        (ZF.exists_singletonInjectionToPowerSet Z I powχ) (ZF.exists_compositionInjection Z I ff gg))).elim
    · exact regζ.isCardinal.1.transitive ν νζ β gt
  have βΛ := hΛ.transitive ζ ζΛ β βζ
  have wβ := (hΛ.mem βΛ).transitive χ χβ ω wχ
  obtain_dep ⟨C,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have layer := ZFC.inaccessible_hereditary_l I CM hw wχ reg strong rank
  obtain_dep ⟨c,R,src⟩ := il_smem_exists_l kp ⟨ω,ZF.v_ordinal_mem_l I Z rank wχ⟩
  obtain_dep ⟨f,bf⟩ := ZFC.inaccessible_enumeration_l I CM hw wχ reg strong rank
  obtain_dep ⟨g,bg⟩ := ZF.exists_inverseBijection Z I bf
  obtain ⟨Pη,pow⟩ := ZF.exists_powerSet Z η
  have upper' i a (e : Rd_entry_d i a s) := meas.1.1.transitive Λ Λm a (upper i a e)
  obtain_dep ⟨B,K,_,_,_,P,Q,F,Fω,_,_,U,E,Jω,ba,tc,_,_,_,pair,words,realWords,_,_,countU,_,_,pool,cntω,np,le,eSub,no,all⟩ :=
    cr_lr_template_trees_l CM hw seq empty row upper' meas acc δκ wdδ ζδ wdζ wβ βζ
  have eB : B = B₀ := Z.1.eq_of_same_members _ _ fun x => (ba.2 x).trans (b₀.2 x).symm
  have eK : K = K₀ := tc_unique_l Z.1 (eB ▸ tc) k₀
  obtain_dep ⟨_,_,_,_,Wₐ,Tpos,Tneg,_,_,_,_,_,_,_,_,_,countA,treesA,pos,neg,proj,comp,templates⟩ :=
    all A (eK.symm ▸ la) (eB.symm ▸ sub)
  obtain_dep ⟨_,_,_,_,Wₑ,Te,Se,_,_,_,_,_,_,_,_,_,countE,treesE,test,testNeg,projE,compE,templatesE⟩ :=
    all E le eSub
  obtain_dep ⟨W,join⟩ := KP.exists_unionOfTwo kp Wₐ Wₑ
  have intoA {T} (h : M.mem T Wₐ) : M.mem T W := (join T).mpr (.inl h)
  have intoE {T} (h : M.mem T Wₑ) : M.mem T W := (join T).mpr (.inr h)
  have trees T (h : M.mem T W) := ((join T).mp h).elim (treesA T) (treesE T)
  have wV := ZF.v_ordinal_mem_l I Z rank wχ
  have bV := ZF.v_function_space_mem_l I Z rank reg.isLimitOrdinal wV (fun _ h => h) ba.2
  obtain_dep ⟨ν,νχ,i,bi⟩ := ZF.hmem_size_l I Z ((layer B).mp bV)
  obtain_dep ⟨k,bk⟩ := ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ν νχ)
  exact ⟨{
    η := η, χ := χ, β := β, C := C, c := c, R := R, power := Pη,
    B := B, P := P, Q := Q, F := F, W := W, U := U, Tpos := Tpos, Tneg := Tneg, Te := Te, Se := Se,
    E := E, Fω := Fω, Jω := Jω, woodin := wdη, omega_lt := wχ, first_lt := Ωχ,
    prepare_lt := ηχ, measure_lt := χβ, bound := βΛ, regular := reg, strong := strong, layer := layer,
    parameter_mem := ZF.h_subsets_l I Z reg.isLimitOrdinal layer bV A (eB.symm ▸ sub),
    test_mem := ZF.h_subsets_l I Z reg.isLimitOrdinal layer bV E eSub,
    source := src, enumerate := ⟨g,bg.1⟩,
    infinite := ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wχ)⟩,
    pow := pow, pow_size := strong.2 η ηχ Pη pow, baire := ba,
    real_size := ZF.exists_compositionInjection Z I bi bk, pair := pair, words := words, real_words := realWords,
    count_words := cntω, n_pair := np, nonanalytic := no,
    count_trees := ZF.countable_union_two_l I Z hw countA countE join, count_measures := countU,
    pool := pool, tree := fun T h => (trees T h).1, represent := fun T h => (trees T h).2,
    pos := intoA pos, neg := intoA neg, test := intoE test, test_neg := intoE testNeg,
    pos_eq := proj, test_eq := projE, complement := comp, test_complement := compE,
    templates := fun n φ => by
      obtain_dep ⟨_,T,S,t,s,_,_,_,_,_,read⟩ := templates n φ
      refine_pack ⟨T,S,intoA t,intoA s,fun x h => (read.1 x h).1,?_⟩
      intro v vB
      obtain_dep ⟨a,b,seq,bB,pack,pos,_,_,_⟩ := read.2 v vB
      exact ⟨a,b,seq,bB,pack,pos⟩,
    test_templates := fun n φ => by
      obtain_dep ⟨_,T,S,t,s,_,_,_,_,_,read⟩ := templatesE n φ
      refine_pack ⟨T,S,intoE t,intoE s,fun x h => (read.1 x h).1,?_⟩
      intro v vB
      obtain_dep ⟨a,b,seq,bB,pack,pos,_,_,_⟩ := read.2 v vB
      exact ⟨a,b,seq,bB,pack,pos⟩ },ξη⟩

theorem co_family_budget_l {ω Ω Λ m B₀ K₀ A : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (acc : Acc M.mem m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀) :
    Nonempty (Co_family_budget_d CM ω Ω Λ A) :=
  (co_family_budget_above_l CM hw hΩ hΛ wΛ cof Λm meas acc b₀ k₀ la sub).elim fun d _ => ⟨d⟩

/-- 从实际树族及预算构造原条件的加强和逐行 A 正确性。
    同一准备扩张保留旧壳上完整的 NS 迹。 -/
theorem co_prepare_budget_l {ω Ω Λ A z X R c κ J P₀ r x p₀ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A)
    (certify : ∀ {NS C}, Co_c1_seed_d CM ω Ω z c X κ J r NS C → M.Domain → Prop)
    (readback : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ y, ¬ M.mem y z) (orig : Co_row_d Z ω c X R κ J P₀)
    (wX : M.mem ω X) (rX : M.mem r X) (xX : M.mem x X)
    (param : Co_parameter_witness_d orig.kp ⟨ω,wX⟩ ⟨κ,orig.kappa_mem⟩ ⟨r,rX⟩ ⟨x,xX⟩)
    (code : Rt_tuple_d (fun i : Fin 3 => [X,J,r].get i) p₀)
    (seed : ∀ {NS Pow}, Ns_ideal_d Ω NS → M.IsPowerSetOf Pow Ω → M.mem Pow d.C →
      ∃ (s : Co_c1_seed_d CM ω Ω z c X κ J r NS d.C) (e : M.Domain),
        M.mem e d.C ∧ certify s e)
    (pull : ∀ {NS C D cD RD cC RC f e e₀ k j n Y J' A'} {s : Co_c1_seed_d CM ω Ω z c X κ J r NS C},
      M.TransitiveSet D → M.TransitiveSet C → Smem_d I cD D RD → Smem_d I cC C RC → Smap_d I ω cD cC D C f →
      M.mem ω D → certify s e → Rd_entry_d e₀ e f → Rd_entry_d k Ω f → Rd_entry_d j (s.v 23) f → Rd_entry_d n NS f →
      (∀ x, M.mem x X → Rd_entry_d x x f) → M.MemberSubset D Y →
      (∀ y, M.mem y D → (M.mem y J' ↔ M.mem y n)) →
      (∀ y, M.mem y A' ↔ M.mem y A ∧ M.mem y Y) → readback Y k j J' A') :
    ∃ (v : Fin 29 → M.Domain) (s : M.Domain) (q : Co_prepared_q_d CM ω Ω A z X p₀ s x v),
      v 8 = z ∧ v 9 = κ ∧ v 10 = J ∧ v 25 = c ∧ v 26 = r ∧ readback q.D q.k.val (v 23) q.J.val q.A₀ := by
  let v : Fin 7 → M.Domain := fun i => [d.χ,d.C,d.B,d.Q,d.P,d.W,d.U].get i
  obtain_dep ⟨S,_,members⟩ := ZF.finite_params_l I Z hw v
  obtain_dep ⟨a,L,reg,_,layer,sL⟩ := ZFC.h_cover_l I CM hw S
  obtain_dep ⟨θ,aθ,strong,cf⟩ := ZFC.strong_limit_cover_l I CM reg.isCardinal.1 d.regular
  obtain_dep ⟨_,f⟩ := cf.hasCofinalSequence
  have lim := f.isLimitOrdinal
  obtain_dep ⟨K,hK⟩ := ZF.h_exists_l I Z strong.1
  obtain_dep ⟨T,ν,tc,νa,bound⟩ := (layer S).mp sL
  have sK : M.mem S K := (hK S).mpr ⟨T,ν,tc,lim.1.transitive a aθ ν νa,bound⟩
  have inside i : M.mem (v i) K := ZF.h_transitive_l I Z hK S sK _ ((members _).mpr ⟨i,rfl⟩)
  have χθ := Prep.h_ordinal_lt_of_mem_l CM strong.1 hK d.regular.isCardinal.1 (inside 0)
  have wθ := lim.1.transitive d.χ χθ ω d.omega_lt
  obtain_dep ⟨b,U,dst₁⟩ := il_smem_exists_l kp ⟨ω,ZF.h_ordinal_l I Z lim hK wθ⟩
  obtain_dep ⟨Θ,H,regΘ,wΘ,hH,kH⟩ := ZFC.h_cover_l I CM hw K
  obtain_dep ⟨cΘ,RΘ,dst⟩ := il_smem_exists_l kp ⟨K,kH⟩
  have tr := ZF.h_transitive_l I Z hH
  obtain_dep ⟨k,hk⟩ := d.enumerate
  obtain_dep ⟨h,s,e,e₀,cert,ej,images,fixed⟩ := co_family_history_l CM (C := d.C) (K := K) (H := H) (Q := d.Q) (P := d.P) (B := d.B)
    (W := d.W) (F := d.F) (Uₜ := d.U) (μ := d.χ) (ν := d.χ) (σ := d.β) (η := d.η)
    certify hw hΩ d.woodin d.regular d.layer d.source d.pow d.pow_size regΘ wΘ hH dst lim χθ hK dst₁ kH
    (inside 1) (inside 3) (tr _ kH _ (inside 4)) (inside 2)
    (ZF.h_transitive_l I Z hK _ (inside 5)) d.count_trees
    (tr _ (tr _ kH _ (inside 6))) d.count_measures d.pair d.words d.baire d.tree d.pool d.represent
    d.infinite d.measure_lt d.measure_lt d.real_size hk d.test d.real_words d.count_words d.n_pair
    d.test_eq d.nonanalytic orig (fun nS _ px pC => seed nS px pC)
  obtain_dep ⟨q,keep,oldTrace⟩ := co_family_prepared_l CM h hw wf hΩ d.woodin d.regular d.omega_lt d.strong
    d.layer d.source hK dst₁ strong cf d.prepare_lt d.first_lt zero orig wX rX xX param
    d.baire d.words d.pos d.neg d.pos_eq d.complement d.templates
  have eq := rt_tuple_unique_l Z.1 h.original_code code
  subst p₀
  have mark := pull h.shells.trD (ZF.h_transitive_l I Z d.layer) h.shells.src₀ d.source h.shells.map₀
    (h.shells.map₀.1.1.input_mem_of_pairMember h.shells.omega₀) cert ej h.height_image (images 23)
    h.ns_image fixed keep oldTrace q.A_trace
  exact_pack ⟨h.v,h.archive,q,h.init.1,h.init.2.1,h.init.2.2.1,h.init.2.2.2.1,h.init.2.2.2.2,q.height_eq.symm ▸ mark⟩

/-- 用实际树和测度预算准备原条件，保留原档案用于再次运输。 -/
theorem co_pmax_prepare_budget_l {ω Ω Λ A z p : M.Domain} (d : Co_family_budget_d CM ω Ω Λ A)
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p) :
    ∃ (p₁ s x : M.Domain) (v : Fin 29 → M.Domain) (q : Co_prepared_q_d CM ω Ω A z P.D p s x v),
      ∃ _code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p₁,
        v 8 = z ∧ v 9 = P.k.val ∧ v 10 = P.J.val ∧ v 25 = P.c ∧ v 26 = P.a.val := by
  obtain_dep ⟨x,hx⟩ := P.parameter
  obtain_dep ⟨V,hV⟩ := P.row_l Z wf hw
  have wD : M.mem ω P.D := Eq.mp (congrArg (fun u => M.mem u P.D) P.omega_eq) P.w.property
  have param : Co_parameter_witness_d hV.kp ⟨ω,wD⟩ ⟨P.k.val,hV.kappa_mem⟩ P.a x := by
    have eq : (⟨ω,wD⟩ : (smdl_structure_l I (R := P.R) hV.model.1.2.1).Domain) = P.w :=
      Subtype.ext P.omega_eq.symm
    have h : Co_parameter_witness_d hV.kp P.w ⟨P.k.val,hV.kappa_mem⟩ P.a x := hx
    rw [eq]
    exact h
  obtain_dep ⟨v,s,q,hz,hk,hJ,hc,ha,_⟩ := co_prepare_budget_l CM d (fun s e => s.p = e) (fun D _ j _ _ => M.mem j D)
    hw wf hΩ zero hV wD P.a.property x.property param P.code
    (fun ns px pC => by
      obtain ⟨s⟩ := co_condition_collapse_seed_l CM hw hΩ ns zero hV P.count P.a.property P.iterable
        d.regular d.first_lt d.layer px pC
      exact ⟨s,s.p,s.inside,rfl⟩)
    (fun _ _ _ _ map _ _ _ _ hj _ _ keep _ _ => keep _ (map.1.1.input_mem_of_pairMember hj))
  obtain ⟨p₁,code⟩ := q.code
  exact_pack ⟨p₁,s,x.val,v,q,code,hz,hk,hJ,hc,ha⟩

/-- 由任意条件实际得到严格加强的条件码及该模型的逐行 C3 证书。 -/
theorem co_pmax_prepare_lr_l {ω Ω Λ m B₀ K₀ A z p : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I b)
    (Λm : M.mem Λ m) (meas : Measurable_d I m)
    (b₀ : Baire_d I ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (P : Co_pmax_condition_d Z ω Ω z p) :
    ∃ (p₁ s x : M.Domain) (v : Fin 29 → M.Domain) (q : Co_prepared_q_d CM ω Ω A z P.D p s x v),
      ∃ code : Rt_tuple_d (fun i : Fin 3 => [q.D,q.J.val,q.a.val].get i) p₁,
        Co_pmax_lt_d Z P (q.condition_l CM code) := by
  obtain ⟨d⟩ := co_family_budget_l CM hw hΩ hΛ wΛ cof Λm meas (wf.apply m) b₀ k₀ la sub
  obtain_dep ⟨p₁,s,x,v,q,code,hz,hk,hJ,hc,ha⟩ := co_pmax_prepare_budget_l CM d hw wf hΩ zero P
  exact_pack ⟨p₁,s,x,v,q,code,q.lt_l CM P code hz hc hk hJ ha⟩

end YesMetaZFC.SetTheory.Pmax
