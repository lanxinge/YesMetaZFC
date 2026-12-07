import YesMetaZFC.SetTheory.Pmax.Hull.CollapsedProjection
import YesMetaZFC.SetTheory.Pmax.Hull.CollapsedAlphabet
import YesMetaZFC.SetTheory.Pmax.Hull.NonanalyticHeight
import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionSet
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryPower
import YesMetaZFC.SetTheory.Pmax.Hull.BranchOmega
import YesMetaZFC.SetTheory.Pmax.Hull.LosSource
import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeTransport
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateConstants
import YesMetaZFC.SetTheory.Filter.Source

/-! # 同一个扩壳和传递坍塌识别整族树的外部投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 两个实际坍塌、回嵌与树限制图。把共用坐标固定后，后续准备可引用同一份树和排斥秩。 -/
structure Mh_family_capture_d (ω χ C a θ K b W P Q F A S μ : M.Domain) where
  B : M.Domain
  Y : M.Domain
  X : M.Domain
  X' : M.Domain
  D : M.Domain
  N : M.Domain
  f : M.Domain
  g : M.Domain
  j : M.Domain
  l : M.Domain
  c₀ : M.Domain
  R₀ : M.Domain
  c₁ : M.Domain
  R₁ : M.Domain
  Q' : M.Domain
  F' : M.Domain
  J : M.Domain
  A' : M.Domain
  χ' : M.Domain
  src₀ : Smem_d I c₀ D R₀
  src₁ : Smem_d I c₁ N R₁
  kpD : (smdl_structure_l I (R := R₀) src₀.1.2.1).Models KP
  kpN : (smdl_structure_l I (R := R₁) src₁.1.2.1).Models KP
  seed : M.MemberSubset S B
  enlarge : M.MemberSubset B Y
  size : M.CardinalLessOrEqual I Y μ
  cut₀ : ∀ x, M.mem x X ↔ M.mem x B ∧ M.mem x C
  cut₁ : ∀ x, M.mem x X' ↔ M.mem x Y ∧ M.mem x K
  trD : M.TransitiveSet D
  trN : M.TransitiveSet N
  count : M.CardinalLessOrEqual I D ω
  mem_cut : M.mem D N
  iso₀ : Mc_iso_d X D f
  iso₁ : Mc_iso_d X' N g
  extends_map : M.MemberSubset f g
  cut_entry : Rd_entry_d C D g
  map₀ : Smap_d I ω c₀ a D C j
  map₁ : Smap_d I ω c₁ b N K l
  inv₀ : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y f
  inv₁ : ∀ x y, Rd_entry_d y x l ↔ Rd_entry_d x y g
  rep₀ : Mh_sigma1_replacement_d (smdl_structure_l I (R := R₀) src₀.1.2.1)
  rep₁ : Mh_sigma1_replacement_d (smdl_structure_l I (R := R₁) src₁.1.2.1)
  theory₀ : Sc_theory_d I ω D R₀
  theory₁ : Sc_theory_d I ω N R₁
  hartogs : ∀ κ cfχ cfθ, M.IsHartogsNumber I κ ω → M.mem κ S → M.mem κ χ →
    M.IsCofinality I cfχ χ → M.mem κ cfχ → M.IsCofinality I cfθ θ → M.mem κ cfθ →
    let D₀ := smdl_structure_l I (R := R₀) src₀.1.2.1
    let N₀ := smdl_structure_l I (R := R₁) src₁.1.2.1
    ∃ κ', Rd_entry_d κ κ' f ∧ Rd_entry_d κ κ' g ∧
      (∃ (w k : D₀.Domain), w.val = ω ∧ k.val = κ' ∧ D₀.IsOmega w ∧
        D₀.IsHartogsNumber (kp_pair_l kpD) k w ∧ Mb_branch_schema_d D₀ k) ∧
      (∃ (w k : N₀.Domain), w.val = ω ∧ k.val = κ' ∧ N₀.IsOmega w ∧
        N₀.IsHartogsNumber (kp_pair_l kpN) k w ∧ Mb_branch_schema_d N₀ k) ∧
      Sc_uniform_d I ω D R₀ κ' ∧ Sc_uniform_d I ω N R₁ κ' ∧
      ∀ u, M.mem u N → M.IsSetFunctionFromTo I u κ' D → M.mem u D
  shared_power : ∀ A A', Rd_entry_d A A' f → (∃ P, M.mem P C ∧ M.IsPowerSetOf P A) →
    ∃ P, M.mem P D ∧ FilterZF.Source_d D A' P ∧ FilterZF.Source_d N A' P
  height_entry : Rd_entry_d χ χ' g
  limit : M.IsLimitOrdinal χ'
  hereditary : Mh_hereditary_d Z src₁ χ' D
  subsets : ∀ Q, M.mem Q D → ∀ X, M.mem X N → M.MemberSubset X Q → M.mem X D
  powers : M.IsStrongLimitCardinal I θ → ∀ Q, M.mem Q N → ∃ P, M.mem P N ∧
    (∀ X, M.mem X P ↔ M.mem X N ∧ M.MemberSubset X Q) ∧
    (M.mem Q D → ∀ X, M.mem X P ↔ M.mem X D ∧ M.MemberSubset X Q)
  omega₀ : Rd_entry_d ω ω j
  omega₁ : Rd_entry_d ω ω l
  fixed_reals : ∀ x, M.mem x X' → Fn0_d ω ω x → Rd_entry_d x x g
  traces₁ : ∀ s t, Rd_entry_d s t g → M.MemberSubset s A → ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x N
  traces₀ : ∀ s t, Rd_entry_d s t f → M.MemberSubset s A → ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x D
  real_image : Rd_entry_d A A' g
  real_trace : ∀ x, M.mem x A' ↔ M.mem x A ∧ M.mem x N
  reals_small : M.mem A C → M.mem A' D
  alphabet_entry : Rd_entry_d Q Q' g
  words : Fseq_space_d I ω Q' F'
  alphabet : ∃ P', M.mem P' N ∧ Rd_entry_d P P' g ∧ M.IsCartesianProduct I Q' ω P'
  tree_restriction : M.IsRestrictionOf I J g W
  tree_function : M.IsSetFunctionFromTo I J W N
  tables : ∀ L F, M.mem L S → M.mem F S → M.IsCartesianProduct I L ω ω → M.IsSetFunctionFromTo I F L ω →
    M.mem L N ∧ M.mem F N ∧ Rd_entry_d L L l ∧ Rd_entry_d F F l
  height : ∀ Ω A₀ J₀ E T, M.IsHartogsNumber I Ω ω → M.mem T W →
    Fseq_space_d I ω ω A₀ → M.CardinalLessOrEqual I A₀ ω → Npair_d I ω J₀ →
    (∀ x, M.mem x E ↔ Tp_projection_d I ω ω Q F T x) → ¬ An_d I ω A₀ A J₀ E → M.MemberSubset Ω N
  ranks : M.IsCardinal I θ → ∀ T₀ T₁ S₀ S₁, Rd_entry_d T₀ S₀ J → Rd_entry_d T₁ S₁ J →
    (∀ x, Tp_projection_d I ω ω Q F T₀ x → ¬ Tp_projection_d I ω ω Q F T₁ x) →
    ∃ D α H, M.mem D N ∧ M.mem α N ∧ M.mem H N ∧ Ka_rank_d ω Q' Q' S₀ S₁ D α H
  projections : ∀ T T', Rd_entry_d T T' J → M.mem T' N ∧ Tree_d F' T' ∧
    (∀ x, Tp_projection_d I ω ω Q' F' T' x ↔ Tp_projection_d I ω ω Q F T x) ∧
    ∃ E E', M.mem E' N ∧ Rd_entry_d E E' g ∧ (∀ x, M.mem x E ↔ Tp_projection_d I ω ω Q F T x) ∧
      (∀ x, M.mem x E' ↔ M.mem x E ∧ M.mem x N) ∧ (M.mem A C → M.mem E' D) ∧
      ∀ x, M.mem x N → ((∃ q, M.mem q N ∧ Mh_branch_d ω Q' T' x q) ↔ M.mem x E')

/-- 从实际可数树族与共用测度池构造同步的大小模型。
    同一坍塌图给出树的背景投影与大模型内实际存在的投影集合。 -/
theorem mh_family_collapse_l {ω Θ H c R χ C a T θ K b U W P Q F Uₜ A S σ μ ν k : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I Θ) (wΘ : M.mem ω Θ) (hH : H_d I Θ H)
    (outer : Smem_d I c H R) (low : Smem_d I a C T) (χlim : M.IsLimitOrdinal χ) (hC : H_d I χ C)
    (high : Smem_d I b K U) (lim : M.IsLimitOrdinal θ) (χθ : M.mem χ θ) (hK : H_d I θ K)
    (kH : M.mem K H) (cK : M.mem C K) (wC : M.mem ω C) (qK : M.mem Q K) (pH : M.mem P H)
    (aK : M.mem A K)
    (seed : M.MemberSubset S H) (smallS : M.CardinalLessOrEqual I S ω)
    (family : M.MemberSubset W K) (smallW : M.CardinalLessOrEqual I W ω)
    (uH : M.MemberSubset Uₜ H) (smallU : M.CardinalLessOrEqual I Uₜ ω)
    (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F) (reals : Baire_d I ω A)
    (trees : ∀ T, M.mem T W → Tree_d F T) (pool : Rq_complete_pool_d ω P σ Uₜ)
    (repr : ∀ T, M.mem T W → ∀ x, Tp_projection_d I ω ω Q F T x → Td_measured_projection_d ω P Q T Uₜ x)
    (inf : M.IsInfiniteCardinal I ω μ) (μσ : M.mem μ σ) (νσ : M.mem ν σ)
    (smallA : M.CardinalLessOrEqual I A μ) (smallC : M.IsSetInjectionFromTo I k C ν) :
    Nonempty (Mh_family_capture_d CM ω χ C a θ K b W P Q F A S μ) := by
  let kp := ZF.modelsKP Z
  let trH := ZF.h_transitive_l I Z hH
  let trK := ZF.h_transitive_l I Z hK
  have wχ : M.mem ω χ := by
    obtain_dep ⟨α,αχ,size⟩ := ZF.hmem_size_l I Z ((hC ω).mp wC)
    rcases (hw.isOrdinal kp).trichotomy Z.1 (χlim.1.mem αχ) (KP.difference_exists_d kp)
      (KP.intersection_exists_d kp ω α) with e | lt | gt
    · exact (Z.1.eq_of_same_members ω α e).symm ▸ αχ
    · exact χlim.1.transitive α αχ ω lt
    · exact (ZF.cardinal_not_le_member_l I Z (ZF.omega_cardinal_l I Z hw) gt size).elim
  have wθ := lim.1.transitive χ χθ ω wχ
  have cH := trH K kH C cK
  have wH := trH C cH ω wC
  have χK := ZF.h_ordinal_l I Z lim hK χθ
  let p (i : Fin 4) := [K,A,χ,P].get i
  obtain_dep ⟨E,e,es⟩ := ZF.finite_params_l I Z hw p
  obtain_dep ⟨S',ins⟩ := KP.exists_unionOfTwo kp S E
  have eH : M.MemberSubset E H := fun x hx => by
    obtain ⟨i,rfl⟩ := (es x).mp hx
    exact Fin.cases kH (Fin.cases (trH K kH A aK) (Fin.cases (trH K kH χ χK) (Fin.cases pH (fun i => Fin.elim0 i)))) i
  have sH : M.MemberSubset S' H := fun x hx => ((ins x).mp hx).elim (seed x) (eH x)
  have small := ZF.countable_union_two_l I Z hw smallS (ZF.finite_countable_l I Z hw e) ins
  obtain_dep ⟨B,cB,RB,Y,cY,RY,bs,be,bc,ys,ye,yμ,wB,CB,qB,sB,WB,by₀,trace,cap⟩ :=
    mh_tree_family_hull_l CM hw reg wΘ hH outer wH pH (trH K kH Q qK) cH sH small
      (fun x hx => trH K kH x (family x hx)) smallW uH smallU pair words reals pool repr inf μσ νσ smallA smallC
  have base i : M.mem (p i) B := sB _ ((ins _).mpr (.inr ((es _).mpr ⟨i,rfl⟩)))
  obtain_dep ⟨X,X',D,N,f,g,j,l,c₀,R₀,c₁,R₁,x,y,trD,trN,dω,fi,gi,sub,cd,dN,DN,src₀,src₁,j₀,l₀,inv₀,inv,wj,wl,fix,rr,rs⟩ :=
    mh_synchronized_collapse_l Z hw outer trH low (ZF.h_transitive_l I Z hC) high trK bs be ys ye by₀ trace CB
      (base 0) cK wC wB bc
  have wf : M.MemberSubset W X' := fun T h => (y T).mpr ⟨by₀ T (WB T h), family T h⟩
  have fn := fn0_function_l kp gi.function
  obtain_dep ⟨Q',_,qq⟩ := fn.2.2 Q ((y Q).mpr ⟨by₀ Q qB,qK⟩)
  obtain_dep ⟨A',_,aa⟩ := fn.2.2 A ((y A).mpr ⟨by₀ A (base 1),aK⟩)
  obtain_dep ⟨χ',_,dd⟩ := fn.2.2 χ ((y χ).mpr ⟨by₀ χ (base 2),χK⟩)
  have cl := (inv C D).mpr cd
  have al := (inv A A').mpr aa
  have χl := (inv χ χ').mpr dd
  have lim' := (l₀.limit_l Z hw trN trK src₁ high χl).mpr χlim
  have hD := mh_hereditary_collapse_l Z hw lim wθ hK hC high src₁ l₀ χl cl
  have kpD := mh_collapse_kp_l CM hw χlim wχ hC low src₀ trD j₀
  have kpN := mh_collapse_kp_l CM hw lim wθ hK high src₁ trN l₀
  have repD : Mh_sigma1_replacement_d (smdl_structure_l I (R := R₀) src₀.1.2.1) :=
    mh_collapse_sigma1_replacement_l CM hw χlim wχ hC low src₀ j₀
  have repN : Mh_sigma1_replacement_d (smdl_structure_l I (R := R₁) src₁.1.2.1) :=
    mh_collapse_sigma1_replacement_l CM hw lim wθ hK high src₁ l₀
  have thD : Sc_theory_d I ω D R₀ := (mh_h_coded_theory_l CM hw χlim wχ hC low).pull_l I Z hw src₀.1 low.1 j₀
  have thN : Sc_theory_d I ω N R₁ := (mh_h_coded_theory_l CM hw lim wθ hK high).pull_l I Z hw src₁.1 high.1 l₀
  let L := smdl_structure_l I (R := R₀) src₀.1.2.1
  let M₀ := smdl_structure_l I (R := R₁) src₁.1.2.1
  have firstUncountable κ cfχ cfθ (hk : M.IsHartogsNumber I κ ω) (ks : M.mem κ S) (kχ : M.mem κ χ)
      (cχ : M.IsCofinality I cfχ χ) (kc : M.mem κ cfχ) (cθ : M.IsCofinality I cfθ θ) (kt : M.mem κ cfθ) :
      ∃ κ', Rd_entry_d κ κ' f ∧ Rd_entry_d κ κ' g ∧
        (∃ (w k : L.Domain), w.val = ω ∧ k.val = κ' ∧ L.IsOmega w ∧
          L.IsHartogsNumber (kp_pair_l kpD) k w ∧ Mb_branch_schema_d L k) ∧
        (∃ (w k : M₀.Domain), w.val = ω ∧ k.val = κ' ∧ M₀.IsOmega w ∧
          M₀.IsHartogsNumber (kp_pair_l kpN) k w ∧ Mb_branch_schema_d M₀ k) ∧
        Sc_uniform_d I ω D R₀ κ' ∧ Sc_uniform_d I ω N R₁ κ' ∧
        (∀ u, M.mem u N → M.IsSetFunctionFromTo I u κ' D → M.mem u D) := by
    have kC := ZF.h_ordinal_l I Z χlim hC kχ
    have kB := sB κ ((ins κ).mpr (.inl ks))
    obtain_dep ⟨k',_,kf⟩ := fi.function.2.1 κ ((x κ).mpr ⟨kB,kC⟩)
    obtain_dep ⟨q,hq,hf⟩ := kf
    have kf : Rd_entry_d κ k' f := ⟨q,hq,hf⟩
    have kg : Rd_entry_d κ k' g := ⟨q,hq,sub q hf⟩
    have kj := (inv₀ κ k').mpr kf
    have kl := (inv κ k').mpr kg
    have kθ := lim.1.transitive χ χθ κ kχ
    have down : ∃ (w k : L.Domain), w.val = ω ∧ k.val = k' ∧ L.IsOmega w ∧
        L.IsHartogsNumber (kp_pair_l kpD) k w ∧ Mb_branch_schema_d L k := by
      obtain_dep ⟨w,h⟩ := mb_collapse_hartogs_l CM hw χlim wχ hC hk low src₀ j₀ wj kj kpD
      exact_pack ⟨_,_,rfl,rfl,w,h,mb_collapse_branch_l CM hw cχ wχ kχ kc hC low src₀ trD j₀ kj⟩
    have up : ∃ (w k : M₀.Domain), w.val = ω ∧ k.val = k' ∧ M₀.IsOmega w ∧
        M₀.IsHartogsNumber (kp_pair_l kpN) k w ∧ Mb_branch_schema_d M₀ k := by
      obtain_dep ⟨w,h⟩ := mb_collapse_hartogs_l CM hw lim wθ hK hk high src₁ l₀ wl kl kpN
      exact_pack ⟨_,_,rfl,rfl,w,h,mb_collapse_branch_l CM hw cθ wθ kθ kt hK high src₁ trN l₀ kl⟩
    have uD := mh_collapse_coded_uniform_l CM hw cχ wχ kχ kc hC low src₀ trD j₀ kj
    have uN := mh_collapse_coded_uniform_l CM hw cθ wθ kθ kt hK high src₁ trN l₀ kl
    exact_pack ⟨k',kf,kg,down,up,uD,uN,mh_collapse_functions_l CM hw cχ wχ kχ kc hC high trK src₁ trN l₀ kl cl⟩
  have subsets := mh_hereditary_subsets_l Z hw χlim hC high trK src₁ trN l₀ cl
  have smallPower A A' (aa : Rd_entry_d A A' f) (ground : ∃ P, M.mem P C ∧ M.IsPowerSetOf P A) :
      ∃ P, M.mem P D ∧ FilterZF.Source_d D A' P ∧ FilterZF.Source_d N A' P := by
    obtain_dep ⟨Q,qC,pow⟩ := ground
    have aj := (inv₀ A A').mpr aa
    have aD := j₀.1.1.input_mem_of_pairMember aj
    obtain_dep ⟨P,pD,_,read⟩ := mh_given_power_collapse_l Z hw low (ZF.h_transitive_l I Z hC) src₀ trD j₀ aj qC pow
    exact ⟨P,pD,read,fun x => (read x).trans ⟨fun ⟨xd,sub⟩ => ⟨DN x xd,sub⟩,
      fun ⟨xn,sub⟩ => ⟨subsets A' aD x xn sub,sub⟩⟩⟩
  have powers (strong : M.IsStrongLimitCardinal I θ) Q (qN : M.mem Q N) : ∃ P, M.mem P N ∧
      (∀ X, M.mem X P ↔ M.mem X N ∧ M.MemberSubset X Q) ∧
      (M.mem Q D → ∀ X, M.mem X P ↔ M.mem X D ∧ M.MemberSubset X Q) := by
    obtain_dep ⟨P,pN,read⟩ := mh_power_collapse_l Z hw lim strong hK high src₁ trN l₀ Q qN
    exact ⟨P,pN,read,fun qD X => (read X).trans ⟨fun ⟨xn,xq⟩ => ⟨subsets Q qD X xn xq,xq⟩,
      fun ⟨xd,xq⟩ => ⟨DN X xd,xq⟩⟩⟩
  have aD := (l₀.member_l I Z hw src₁ high al cl).mpr
  obtain_dep ⟨F',space'⟩ := ZF.fseq_space_exists_l I Z hw Q'
  obtain_dep ⟨J,cut⟩ := ZF.exists_restriction Z I g W
  have re s (h : M.MemberSubset s A) x (xs : M.mem x s) := fn0_of_function_l kp ((reals.2 x).mp (h x xs))
  have reals' := rr A A' aa (re A (fun _ h => h))
  have capture T (tW : M.mem T W) (x : M.Domain) (hx : Tp_projection_d I ω ω Q F T x) : ∃ q,
      M.IsSetFunctionFromTo I q ω Q ∧ M.IsLeftFunctionProjection I x q ω ω ∧
      ∀ n, M.mem n ω → ∃ s, M.mem s X' ∧ M.mem s T ∧ M.IsRestrictionOf I s q n := by
    obtain_dep ⟨q,fq,left,all⟩ := cap T tW x hx
    exact ⟨q,fq,left,fun n hn => (all n hn).imp fun s h => ⟨(y s).mpr ⟨h.1,trK T (family T tW) s h.2.1⟩,h.2⟩⟩
  have collapsed {T T'} (tW : M.mem T W) (tt : Rd_entry_d T T' g) :=
    mh_collapsed_projection_l Z hw trN trK src₁ high l₀ gi inv wl qq tt words space' (trees T tW) (capture T tW)
  have finiteTables L F (lS : M.mem L S) (fS : M.mem F S) (prod : M.IsCartesianProduct I L ω ω)
      (fn₀ : M.IsSetFunctionFromTo I F L ω) : M.mem L N ∧ M.mem F N ∧ Rd_entry_d L L l ∧ Rd_entry_d F F l := by
    have wK := ZF.h_ordinal_l I Z lim hK wθ
    have lK := ZF.h_product_limit_l Z hw lim wθ hK wK wK prod
    have fK := kq_function_hmem_l Z hw lim wθ hK lK wK fn₀
    have owns x (hx : M.mem x S) (xK : M.mem x K) : M.mem x X' :=
      (y x).mpr ⟨by₀ x (sB x ((ins x).mpr (.inl hx))),xK⟩
    obtain_dep ⟨L',lN,ll⟩ := fn.2.2 L (owns L lS lK)
    obtain_dep ⟨F',fN,ff⟩ := fn.2.2 F (owns F fS fK)
    have ll' := (inv L L').mpr ll
    have ff' := (inv F F').mpr ff
    obtain ⟨rfl,rfl⟩ := kq_pair_preimage_l Z hw trN trK src₁ high l₀ kpN (mh_h_kp_l CM hw lim wθ hK high)
      (l₀.1.1.input_mem_of_pairMember wl) ll' ff' prod fn₀
    exact ⟨lN,fN,ll',ff'⟩
  have alphabet : ∃ P', M.mem P' N ∧ Rd_entry_d P P' g ∧ M.IsCartesianProduct I Q' ω P' := by
    obtain_dep ⟨C₀,ν,tc,νθ,νsize⟩ := (hK Q).mp qK
    obtain_dep ⟨z,_,zω⟩ := hw.1.1
    have pK : M.mem P K := (hK P).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun ξ ξP => by
      obtain_dep ⟨r,rp⟩ := (I).total z ξ
      have rq := (pair r).mpr ⟨z,zω,ξ,ξP,rp⟩
      exact (KPair_d.mem_l M rp tc.1 (tc.1 Q tc.2.1 r rq)).2) νθ νsize)
    obtain_dep ⟨P',pN,pp⟩ := fn.2.2 P ((y P).mpr ⟨by₀ P (base 3),pK⟩)
    exact ⟨P',pN,pp,(mh_product_collapse_l Z hw src₁ high trN trK l₀ kpN
      (mh_h_kp_l CM hw lim wθ hK high) ((inv Q Q').mpr qq) wl ((inv P P').mpr pp)).mpr pair⟩
  have height Ω A₀ J₀ E T (hΩ : M.IsHartogsNumber I Ω ω) (tW : M.mem T W)
      (nseq : Fseq_space_d I ω ω A₀) (ncount : M.CardinalLessOrEqual I A₀ ω) (np : Npair_d I ω J₀)
      (ext : ∀ x, M.mem x E ↔ Tp_projection_d I ω ω Q F T x) (no : ¬ An_d I ω A₀ A J₀ E) :
      M.MemberSubset Ω N := by
    obtain_dep ⟨P',pN,_,prod⟩ := alphabet
    obtain_dep ⟨ν,nN,on,small⟩ := mh_collapse_ordinal_bound_l CM hw lim wθ hK high src₁ trN l₀ kpN pN
    obtain_dep ⟨T',_,tt⟩ := fn.2.2 T (wf T tW)
    have h := (collapsed tW tt).2
    exact mh_nonanalytic_height_l CM hw hΩ trN nN on small prod space' reals nseq ncount np
      (fun x => (ext x).trans (h x).symm) no
  have fstRank (card : M.IsCardinal I θ) T₀ T₁ S₀ S₁ (a : Rd_entry_d T₀ S₀ J) (b : Rd_entry_d T₁ S₁ J)
      (no : ∀ x, Tp_projection_d I ω ω Q F T₀ x → ¬ Tp_projection_d I ω ω Q F T₁ x) :
      ∃ D α H, M.mem D N ∧ M.mem α N ∧ M.mem H N ∧ Ka_rank_d ω Q' Q' S₀ S₁ D α H := by
    obtain_dep ⟨aW,ag⟩ := (cut.2 T₀ S₀).mp a
    obtain_dep ⟨bW,bg⟩ := (cut.2 T₁ S₁).mp b
    obtain_dep ⟨D,α,H,dK,aK,hH,rank⟩ := ka_rank_hmem_l Z hw (ZFC.dc_l I CM hw) lim wθ card hK (family T₀ aW) (family T₁ bW)
      pair words words (trees T₀ aW) (trees T₁ bW) no
    have ql := (inv Q Q').mpr qq
    exact ka_rank_collapse_l Z hw hK trN src₁ high l₀ wl ql ql ((inv T₀ S₀).mpr ag) ((inv T₁ S₁).mpr bg) dK aK hH rank
  refine ⟨⟨B,Y,X,X',D,N,f,g,j,l,c₀,R₀,c₁,R₁,Q',F',J,A',χ',src₀,src₁,kpD,kpN,fun t ht => sB t ((ins t).mpr (.inl ht)),by₀,yμ,
    x,y,trD,trN,dω,dN,fi,gi,sub,cd,j₀,l₀,inv₀,inv,repD,repN,thD,thN,firstUncountable,smallPower,dd,lim',hD,subsets,powers,wj,wl,fix,fun s t st h => rr s t st (re s h),
    fun s t st h => rs s t st (re s h),aa,reals',aD,qq,space',alphabet,cut,cut.isSetFunctionFromTo fn wf,finiteTables,height,fstRank,
    fun T T' e => ?_⟩⟩
  obtain_dep ⟨tW,tt⟩ := (cut.2 T T').mp e
  obtain_dep ⟨tree,external⟩ := collapsed tW tt
  have ql := (inv Q Q').mpr qq
  have tl := (inv T T').mpr tt
  obtain_dep ⟨E,E',en,el,subE,base,traceE⟩ := mh_projection_set_l Z hw lim hK high src₁ trN l₀ wl ql tl al words reals
  have ee := (inv E E').mp el
  have trace' := rr E E' ee (re E subE)
  have eD (ac : M.mem A C) : M.mem E' D := subsets A' (aD ac) E' en fun x h =>
    (reals' x).mpr ⟨subE x ((trace' x).mp h).1,((trace' x).mp h).2⟩
  refine_pack ⟨fn.output_mem_of_pairMember tt,tree,external,E,E',en,ee,base,trace',eD,fun x h => ?_⟩
  let N₀ := smdl_structure_l I (R := R₁) src₁.1.2.1
  let w : N₀.Domain := ⟨ω,l₀.1.1.input_mem_of_pairMember wl⟩
  let ρ : Env N₀ 4 := ⟨fun i => [w,⟨Q',l₀.1.1.input_mem_of_pairMember ql⟩,
    ⟨T',l₀.1.1.input_mem_of_pairMember tl⟩,⟨x,h⟩].get i,fun _ => w⟩
  have r := mh_projection_model_l Z src₁ trN ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  exact r.symm.trans ((mh_projection_transfer_l Z hw lim hK high src₁ trN l₀ wl ql tl words h).trans (traceE x h).symm)

/-- 任意实际模板族由有限字词空间统一界住。若字母表已在原强极限壳中，
    整个树族也在该壳中，可以直接用作同步扩壳的树族参数。 -/
theorem mh_tree_family_hmem_l {ω θ K Q F W : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (strong : M.IsStrongLimitCardinal I θ)
    (hK : H_d I θ K) (qK : M.mem Q K) (words : Fseq_space_d I ω Q F)
    (trees : ∀ T, M.mem T W → Tree_d F T) : M.mem F K ∧ M.mem W K := by
  let kp := ZF.modelsKP Z
  have wK := ZF.h_ordinal_l I Z lim hK wθ
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I ω Q
  have pK := ZF.h_product_limit_l Z hw lim wθ hK wK qK prod
  obtain_dep ⟨A,pow⟩ := ZF.exists_powerSet Z P
  have aK := mh_power_hmem_l Z lim strong hK pK pow
  have fK := ZF.h_subsets_l I Z lim hK aK F fun s hs => by
    obtain_dep ⟨n,nw,fn⟩ := (words s).mp hs
    apply (pow s).mpr
    intro p ps
    obtain_dep ⟨i,y,c⟩ := fn.1.1 p ps
    have edge : Rd_entry_d i y s := ⟨p,c,ps⟩
    exact (prod p).mpr ⟨i,hw.transitive kp n nw i (fn.input_mem_of_pairMember edge),y,fn.output_mem_of_pairMember edge,c⟩
  obtain_dep ⟨B,bpow⟩ := ZF.exists_powerSet Z F
  have bK := mh_power_hmem_l Z lim strong hK fK bpow
  exact ⟨fK,ZF.h_subsets_l I Z lim hK bK W fun t ht => (bpow t).mpr (trees t ht).1⟩

end YesMetaZFC.SetTheory.Pmax
