import YesMetaZFC.Model.Forcing.Ground.RankRealNames
import YesMetaZFC.SetTheory.HereditaryAlgebra
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRoot
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection

section _merged_0_CountableSharpTreeNames
/-! # 初始树的小传递源覆盖扩张中的全部实数名 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ck_bound_hereditary_l {ω κ H P b D τ : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ) (above : M.mem ω κ) (hH : H_d I κ H)
    (pH : M.mem P H) (dH : M.mem D H)
    (ready : ∀ d s, M.mem d D → Check_d M b d s → M.mem s H)
    (name : Ck_bound_d P b D τ) : M.mem τ H := by
  have tr := ZF.h_transitive_l I Z hH
  obtain_dep ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I D P
  have xH := ZFC.h_product_l zC hw reg above hH dH pH prod
  obtain_dep ⟨μ,hμ,small⟩ := ZF.hmem_size_l I Z ((hH X).mp xH)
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
    obtain_dep ⟨s,p,d,sp,hp,hd,check⟩ := name v hv
    obtain_dep ⟨w,dp⟩ := (I).total d p
    exact ⟨w,(prod w).mpr ⟨d,hd,p,hp,dp⟩,(sat v w).mpr ⟨s,p,d,sp,dp,check⟩⟩
  have unique v w w' (h : φ.denote ρ v w) (h' : φ.denote ρ v w') : w = w' := by
    obtain_dep ⟨s,p,d,sp,dp,ds⟩ := (sat v w).mp h
    obtain_dep ⟨s',p',d',sp',dp',ds'⟩ := (sat v w').mp h'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sp'
    have eq := check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z)) b d d' s ds ds'
    exact (I).unique dp (eq.symm ▸ dp')
  obtain_dep ⟨F,fn,edges⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := τ) (target := X)
    (fun v hv => (complete v hv).imp fun _ h => h.2) (fun v _ => unique v)
    (fun v w hv h => (complete v hv).elim fun w' h' => unique v w' w h'.2 h ▸ h'.1)
  have inj : M.IsSetInjectionFromTo I F τ X := ⟨fn,by
    intro v v' w vw vw'
    obtain_dep ⟨s,p,d,sp,dp,ds⟩ := (sat v w).mp ((edges v w).mp vw).2
    obtain_dep ⟨s',p',d',sp',dp',ds'⟩ := (sat v' w).mp ((edges v' w).mp vw').2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dp dp'
    have eq := check_unique_l M Z.1 (check_ind_l M Z) b d s s' ds ds'
    exact (I).unique sp (eq.symm ▸ sp')⟩
  obtain_dep ⟨G,hG⟩ := small
  apply ZFC.h_small_closed_l I zC hw reg above hH ?_ hμ (ZF.exists_compositionInjection Z I inj hG)
  intro v hv
  obtain_dep ⟨s,p,d,sp,hp,hd,check⟩ := name v hv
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
    obtain_dep ⟨d,s,hd,ds,pair⟩ := (check_mem_l M Z.1 (check_ind_l M Z) ct v).mp hv
    exact_pack ⟨s,b,d,pair,hb,hd,ds⟩))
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
  obtain_dep ⟨b,hb⟩ := g.inhabited
  have hbP := (gen.proper b.val hb).1
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l O' Z gen hb
  have eq : j = k := funext fun a => (gval_check_map_l O' Z gen hb j jc a (k a)).mp (ground a)
  subst j
  obtain_dep ⟨D,square⟩ := ZF.exists_cartesianProduct native (kp_pair_l (ZF.modelsKP native)) w w
  have sq := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) Subtype.val inj full square
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hered above
  have dH := ZFC.h_product_l zC hw reg above hered wH wH sq
  obtain_dep ⟨A,pool⟩ := ck_pool_exists_l Z hbP D.val
  obtain_dep ⟨t,check,_,_⟩ := zf_check_l M Z hbP D.val
  have sqW := image_product_l (hEN := ZW.1) (hPN := KP.exists_pair (ZF.modelsKP ZW)) k ji jf sq
  refine ⟨g,fun x real => ?_⟩
  have sub : W.MemberSubset x (k D.val) := by
    intro v hv
    obtain_dep ⟨a,ha,d,hd,pair⟩ := real.1 v hv
    exact (sqW v).mpr ⟨a,ha,d,hd,pair⟩
  obtain_dep ⟨τ,hτ,value⟩ := pool.represent_l Z O' hbP check gen (jc D.val t check) sub
  have bounded := (pool τ).mp hτ
  let τ₀ : N.Domain := ⟨τ,contains τ (ck_bound_small_l zC hw reg above hered pH hbP dH bounded)⟩
  have boundN := (image_ck_bound_l native Z Subtype.val inj full).mpr (show Ck_bound_d P.val b.val D.val τ₀.val from bounded)
  exact ⟨τ₀,boundN.real_pull_l native Z Subtype.val inj full square O g gen (fun _ => Iff.rfl) hb k ground value real⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_CountableSharpTreeNames

section _merged_1_CountableSharpTreeCover
/-! # 新增实数进入初始树的同一求值分支 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在实际指定小扩张中，每个实数都给出原名字运行树的分支。
    所得支撑壳的真实坍塌保留给定接受条件，并重新求值为同一个实数。 -/
theorem Nr_link_d.hereditary_cover_l
    {κ H₀ c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C A₁ A₂ Y a b c' d' l r F A
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An : M.Domain}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V p₀ b₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (certificate : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ) (hered : H_d I κ H₀)
    (contains : M.MemberSubset H₀ X) (pH : M.mem P.val H₀)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    {G : M.Domain → Prop} (gen : Generic_d M P.val V.val P.val G)
    (g₀ : G p₀.val) (gb : G b₀.val)
    (j : M.Domain → (Internal.extension_l M Z P.val V.val P.val G).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, y ∈ j a ↔ ∃ t, M.mem t a ∧ j t = y)
    (ground : ∀ a, Gval_d M P.val V.val P.val G a (j a))
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg A₁ A₂ Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (params : Jt_params_d ω.val X P.val V.val C) :
    let W := Internal.extension_l M Z P.val V.val P.val G
    let O' := image_cond_order_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I Z hw))) Z.1
      Subtype.val (fun _ _ eq => Subtype.ext eq) (smem_full_l I source trans) O
    let ZW := preserves_zf_l O' Z gen
    ∀ x : W.Domain, Fn0_d (j ω.val) (j ω.val) x →
      ∃ q, Fn0_d (j ω.val) (j Yn) q ∧ Branch_d (j Fn) (j An) q ∧
        (∀ i v, Entry_d W i v x ↔ ∃ z t, Entry_d W i z q ∧ KPair_d W z v t) ∧
        ∃ N cN H' B π h cB RB P' V' U,
          Gh_collapse_d ZW (j ω.val) (j c) (j X) N cN (j P.val) (j V.val) H' B π h cB RB P' V' U ∧
          Fn_bg_d B P' V' P' (j ω.val) (j ω.val) U x ∧
          ∃ p, Rd_entry_d (j p₀.val) p π ∧ W.mem p U := by
  let W := Internal.extension_l M Z P.val V.val P.val G
  let N := smdl_structure_l I (R := R) source.1.2.1
  let native := ZFC.models_zf_l (certificate.native_l I Z hw)
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I source trans
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val ni nf O
  let zWC := preserves_zfc_l O' zC gen
  let ZW := ZFC.models_zf_l zWC
  have hw' := image_omega_l (hEN := ZW.1) j ji jf Z (internal_foundation_l O' Z gen) hw
    (fun D => KP.difference_exists_d (ZF.modelsKP ZW) D (j ω.val))
  obtain_dep ⟨source',trans',native',U,_,e,point,_,elem,trace,g,values⟩ :=
    Smem_d.extension_source_l Z source trans native O gen j ji jf ground
  let N' := smdl_structure_l (kp_pair_l (ZF.modelsKP ZW)) (R := j R) source'.1.2.1
  let f : N.Domain → N'.Domain := fun a => ⟨j a.val,(image_member_l j ji jf).mpr a.property⟩
  have eq : e = f := funext fun a => Subtype.ext (point a)
  subst e
  have O'' := em_order_l native.1 native'.1 f elem O
  have certificate' := image_zc_model_l j ji jf Z ZW hw hw' certificate
  have sh' := image_sh_tree_l Z ZW j ji jf hw hw' sh
  have gn' := image_gn_tree_l j ji jf Z ZW hw hw' gn
  have joint' := image_jt_tree_l Z ZW j ji jf hw hw' joint
  have link' := image_nr_link_l Z ZW j ji jf hw hw' joint link
  have params' := image_jt_params_l Z ZW j ji jf params
  have names := (Smem_d.hereditary_real_names_l zC hw reg above hered source trans contains native pH ω.property O gen j ground).2
  dsimp only
  intro x real
  obtain ⟨τ,named⟩ := names x real
  obtain_dep ⟨N,cN,RN,H',q,q',h',t',z',v',s',w',B,π,h,cB,RB,P',V',U',fq',branch',cols,_,_,_,collapse,ev,hp,_⟩ :=
    link'.complete_l zWC source' trans' (f ω) (f P) (f V) (f p₀) (f b₀) (f τ)
      hw' certificate' O'' g sh' gn' joint' params' ((trace p₀).mpr g₀) ((trace b₀).mpr gb)
      real (values ω τ x named)
  refine_pack ⟨q',fn0_of_function_l (ZF.modelsKP ZW) fq',branch',fun i v => (cols.query.2 i v).trans ?_,
    N,cN,H',B,π,h,cB,RB,P',V',U',collapse,ev,hp⟩
  constructor
  · rintro ⟨z,iz,zv⟩
    have hz := fq'.output_mem_of_pairMember iz
    obtain_dep ⟨a,_,t,_,pair⟩ := (link'.tree.letters.product z).mp hz
    have za := (link'.tree.letters.read z a t hz pair).1
    have eq := link'.tree.letters.query.1.2 z a v za zv
    exact ⟨z,t,iz,eq ▸ pair⟩
  · rintro ⟨z,t,iz,pair⟩
    exact ⟨z,iz,(link'.tree.letters.read z v t (fq'.output_mem_of_pairMember iz) pair).1⟩

/-- 实际建立同一个原名字树。给定的小力迫一旦产生实数，原树的规范像就有以该实数为首坐标的分支。 -/
theorem cr_initial_tree_core_l {κ H c X R B : M.Domain}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (certificate : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ) (hered : H_d I κ H)
    (contains : M.MemberSubset H X) (pH : M.mem P.val H)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (params : Fn0_d ω.val X B) :
    ∃ Y L A, Fseq_space_d I ω.val Y L ∧ Tree_d L A ∧
      ∀ {G : M.Domain → Prop} (_ : Generic_d M P.val V.val P.val G)
        (j : M.Domain → (Internal.extension_l M Z P.val V.val P.val G).Domain),
        (∀ a, Gval_d M P.val V.val P.val G a (j a)) →
        let W := Internal.extension_l M Z P.val V.val P.val G
        ∀ x : W.Domain, Fn0_d (j ω.val) (j ω.val) x →
          ∃ q, Fn0_d (j ω.val) (j Y) q ∧ Branch_d (j L) (j A) q ∧
            ∀ i v, Entry_d W i v x ↔ ∃ z t, Entry_d W i z q ∧ KPair_d W z v t := by
  obtain_dep ⟨C,registered,_⟩ := jt_params_l Z hw P.property V.property params
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have em : M.CardinalLessOrEqual I o ω.val := ZF.exists_inclusionInjection Z I (fun a ha => (empty a ha).elim)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sh,_⟩ := sh_tree_exists_l zC hw source.1
    (fun a ha => (empty a ha).elim) em
  obtain_dep ⟨_,_,_,_,_,_,_,_,gn⟩ := gn_tree_exists_l Z hw X P.val V.val
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,joint⟩ := jt_tree_l Z (C := C) hw sh.left gn.left gn.right gn.condition
    sh.sequences gn.sequences sh.tree gn.tree
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,Y,_,_,L,A,link⟩ := nr_link_l Z hw joint V.val
  refine_pack ⟨Y,L,A,link.tree.sequences,link.tree.tree,?_⟩
  intro G gen j ground
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  let p₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain :=
    ⟨p,trans P.val P.property p (gen.proper p hp).1⟩
  let native := ZFC.models_zf_l (certificate.native_l I Z hw)
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
    (smem_full_l I source trans) O
  obtain_dep ⟨k,kc,jf,ji⟩ := check_map_l O' Z gen hp
  have eq : k = j := funext fun a => (gval_check_map_l O' Z gen hp k kc a (j a)).mp (ground a)
  subst k
  dsimp only
  intro x real
  obtain_dep ⟨q,qf,qb,read,_⟩ := link.hereditary_cover_l zC source trans ω P V p₀ p₀ hw certificate
    reg above hered contains pH O gen hp hp j ji jf ground sh gn joint registered x real
  exact ⟨q,qf,qb,read⟩

open SetTheory.Stationary SetTheory.LargeCardinal

/-- 在指定的实际扩张中，源的名字池覆盖全部实数。
    对同一名字在原泛型上读出一个接受符号，构造对应地面树的实际像枝。 -/
theorem cr_signed_extension_cover_l
    {κ H₀ c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An positive negative : M.Domain}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (certificate : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ) (hered : H_d I κ H₀)
    (contains : M.MemberSubset H₀ X) (pH : M.mem P.val H₀)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (name : Name_d (smdl_structure_l I (R := R) source.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (params : Jt_params_d ω.val X P.val V.val C)
    (pos : Qs_tree_d Z (cr_tree_root_m true) link.tree σ.val a₀.val positive)
    (neg : Qs_tree_d Z (cr_tree_root_m false) link.tree σ.val a₀.val negative)
    {G : M.Domain → Prop} (gen : Generic_d M P.val V.val P.val G)
    (j : M.Domain → (extension_l M Z P.val V.val P.val G).Domain)
    (ground : ∀ a, Gval_d M P.val V.val P.val G a (j a)) :
    let W := extension_l M Z P.val V.val P.val G
    let native := ZFC.models_zf_l (certificate.native_l I Z hw)
    let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
      (smem_full_l I source trans) O
    let ZW := preserves_zf_l O' Z gen
    ∀ x : W.Domain, Fn0_d (j ω.val) (j ω.val) x →
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j positive) x ∨
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j negative) x := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  let native := ZFC.models_zf_l (certificate.native_l I Z hw)
  have full := smem_full_l I source trans
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq) full O
  let ZW := preserves_zf_l O' Z gen
  let W := extension_l M Z P.val V.val P.val G
  let G₀ : N.Domain → Prop := G ∘ Subtype.val
  let U := extension_l N native P V P G₀
  obtain_dep ⟨g,names⟩ := Smem_d.hereditary_real_names_l zC hw reg above hered source trans contains native pH
    ω.property O gen j ground
  obtain_dep ⟨b,hb⟩ := g.inhabited
  obtain_dep ⟨j₀,checks,jf,ji⟩ := check_map_l O' Z gen hb
  have eq : j₀ = j := funext fun a => (gval_check_map_l O' Z gen hb j₀ checks a (j a)).mp (ground a)
  subst j₀
  dsimp only
  intro x real
  obtain ⟨τ,named⟩ := names x real
  obtain_dep ⟨k,y,value,check,typed,graph⟩ := named
  obtain_dep ⟨z,zv⟩ := name_value_l (R := V) (z := P) (U := G₀) name
  let ρ : Env U 4 := ⟨fun i => [z,k ω,k a₀,y].get i,fun _ => z⟩
  let ZU := preserves_zf_l O native g
  have branch (s : Bool) (B : M.Domain) (tree : Qs_tree_d Z (cr_tree_root_m s) link.tree σ.val a₀.val B)
      (sat : Formula.satisfies ρ (cr_tree_root_m s)) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j B) x := by
    obtain_dep ⟨p,hp,force⟩ := (qs_truth_l native O g (cr_tree_root_closed_l s) (ω := ω) (a := a₀)
      hb k check zv value).mpr sat
    obtain_dep ⟨q,fq,br,read⟩ := tree.extension_complete_l zC (cr_tree_root_closed_l s) source trans ω P V σ a₀ p b τ
      hw certificate O gen j ji jf ground sh gn joint link params hp hb real ⟨k,y,value,check,typed,graph⟩ name force
    exact ⟨q,fn0_function_l (ZF.modelsKP ZW) fq,br,⟨fn0_function_l (ZF.modelsKP ZW) real,read⟩⟩
  by_cases hx : Cr_real_query_d ZU (k ω) (k a₀) y
  · exact .inl (branch true positive pos ((cr_tree_root_sat_l ZU true ρ).mpr hx))
  · exact .inr (branch false negative neg ((cr_tree_root_sat_l ZU false ρ).mpr hx))

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_CountableSharpTreeCover
