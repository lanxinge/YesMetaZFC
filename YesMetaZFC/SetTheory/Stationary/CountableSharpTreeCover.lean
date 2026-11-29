import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeNames
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRoot
import YesMetaZFC.SetTheory.LargeCardinal.Game.ShiftedProjection

/-! # 新增实数进入初始树的同一求值分支 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨source',trans',native',U,_,e,point,_,elem,trace,g,values⟩ :=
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
  obtain ⟨N,cN,RN,H',q,q',h',t',z',v',s',w',B,π,h,cB,RB,P',V',U',fq',branch',cols,_,_,_,collapse,ev,hp,_⟩ :=
    link'.complete_l zWC source' trans' (f ω) (f P) (f V) (f p₀) (f b₀) (f τ)
      hw' certificate' O'' g sh' gn' joint' params' ((trace p₀).mpr g₀) ((trace b₀).mpr gb)
      real (values ω τ x named)
  refine ⟨q',fn0_of_function_l (ZF.modelsKP ZW) fq',branch',fun i v => (cols.query.2 i v).trans ?_,
    N,cN,H',B,π,h,cB,RB,P',V',U',collapse,ev,hp⟩
  constructor
  · rintro ⟨z,iz,zv⟩
    have hz := fq'.output_mem_of_pairMember iz
    obtain ⟨a,_,t,_,pair⟩ := (link'.tree.letters.product z).mp hz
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
  obtain ⟨C,registered,_⟩ := jt_params_l Z hw P.property V.property params
  obtain ⟨o,empty,_⟩ := hw.1.1
  have em : M.CardinalLessOrEqual I o ω.val := ZF.exists_inclusionInjection Z I (fun a ha => (empty a ha).elim)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sh,_⟩ := sh_tree_exists_l zC hw source.1
    (fun a ha => (empty a ha).elim) em
  obtain ⟨_,_,_,_,_,_,_,_,gn⟩ := gn_tree_exists_l Z hw X P.val V.val
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,joint⟩ := jt_tree_l Z (C := C) hw sh.left gn.left gn.right gn.condition
    sh.sequences gn.sequences sh.tree gn.tree
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,Y,_,_,L,A,link⟩ := nr_link_l Z hw joint V.val
  refine ⟨Y,L,A,link.tree.sequences,link.tree.tree,?_⟩
  intro G gen j ground
  obtain ⟨p,hp⟩ := gen.inhabited
  let p₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain :=
    ⟨p,trans P.val P.property p (gen.proper p hp).1⟩
  let native := ZFC.models_zf_l (certificate.native_l I Z hw)
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
    (smem_full_l I source trans) O
  obtain ⟨k,kc,jf,ji⟩ := check_map_l O' Z gen hp
  have eq : k = j := funext fun a => (gval_check_map_l O' Z gen hp k kc a (j a)).mp (ground a)
  subst k
  dsimp only
  intro x real
  obtain ⟨q,qf,qb,read,_⟩ := link.hereditary_cover_l zC source trans ω P V p₀ p₀ hw certificate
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
  obtain ⟨g,names⟩ := Smem_d.hereditary_real_names_l zC hw reg above hered source trans contains native pH
    ω.property O gen j ground
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨j₀,checks,jf,ji⟩ := check_map_l O' Z gen hb
  have eq : j₀ = j := funext fun a => (gval_check_map_l O' Z gen hb j₀ checks a (j a)).mp (ground a)
  subst j₀
  dsimp only
  intro x real
  obtain ⟨τ,named⟩ := names x real
  obtain ⟨k,y,value,check,typed,graph⟩ := named
  obtain ⟨z,zv⟩ := name_value_l (R := V) (z := P) (U := G₀) name
  let ρ : Env U 4 := ⟨fun i => [z,k ω,k a₀,y].get i,fun _ => z⟩
  let ZU := preserves_zf_l O native g
  have branch (s : Bool) (B : M.Domain) (tree : Qs_tree_d Z (cr_tree_root_m s) link.tree σ.val a₀.val B)
      (sat : Formula.satisfies ρ (cr_tree_root_m s)) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZW)) (j ω.val) (j ω.val) (j Yn) (j Fn) (j B) x := by
    obtain ⟨p,hp,force⟩ := (qs_truth_l native O g (cr_tree_root_closed_l s) (ω := ω) (a := a₀)
      hb k check zv value).mpr sat
    obtain ⟨q,fq,br,read⟩ := tree.extension_complete_l zC (cr_tree_root_closed_l s) source trans ω P V σ a₀ p b τ
      hw certificate O gen j ji jf ground sh gn joint link params hp hb real ⟨k,y,value,check,typed,graph⟩ name force
    exact ⟨q,fn0_function_l (ZF.modelsKP ZW) fq,br,⟨fn0_function_l (ZF.modelsKP ZW) real,read⟩⟩
  by_cases hx : Cr_real_query_d ZU (k ω) (k a₀) y
  · exact .inl (branch true positive pos ((cr_tree_root_sat_l ZU true ρ).mpr hx))
  · exact .inr (branch false negative neg ((cr_tree_root_sat_l ZU false ρ).mpr hx))

end YesMetaZFC.Model.Forcing.Internal
