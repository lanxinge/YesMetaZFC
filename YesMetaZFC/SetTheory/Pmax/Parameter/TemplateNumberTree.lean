import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberEdgeRule
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix

/-! # 禁止词的两列检查树及其实际投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

private theorem kq_avoid_branch_l {T F B f : M.Domain}
    (nodes : ∀ s, M.mem s T ↔ M.mem s F ∧ Af_avoid_d B s)
    (sub : M.MemberSubset B F) : Branch_d F T f ↔ Af_avoid_d B f := by
  constructor
  · intro branch s sB sf
    exact ((nodes s).mp (branch s (sub s sB) sf)).2 s sB (fun _ h => h)
  · intro avoid s sF sf
    exact (nodes s).mpr ⟨sF,fun b hb bs => avoid b hb (fun x hx => sf x (bs x hx))⟩

private theorem kq_zip_chart_l {ω Q N d h x f w : M.Domain}
    (digits : Npair_d I ω N) (fw : Fn0_d ω Q w) (fx : Fn0_d ω ω x) (ff : Fn0_d ω ω f)
    (zip : Td_zip_d x f w) (fd : M.IsSetFunctionFromTo I d Q ω) (fh : M.IsSetFunctionFromTo I h Q ω)
    (chart : ∀ q a b i, M.mem q Q → KPair_d M q a b → Np_d I N a b i → Rd_entry_d q i d ∧ Rd_entry_d q b h) :
    ∃ p, Fn0_d ω ω p ∧ Rp_d I N x f p ∧ Fseq_recode_d I d w p ∧ Fseq_recode_d I h w f := by
  obtain ⟨p,fp,rec⟩ := ZF.fseq_compose_l I Z fd (fn0_function_l K fw)
  have typed {k a b q : M.Domain} (ka : Rd_entry_d k a x) (kb : Rd_entry_d k b f)
      (qab : KPair_d M q a b) := (fw.bound_l ((zip k q).mpr ⟨a,b,ka,kb,qab⟩)).2
  have rp : Rp_d I N x f p := by
    refine ⟨fp.1.1,fun k i => (rec.2 k i).trans ⟨?_,?_⟩⟩
    · rintro ⟨q,kq,qi⟩
      obtain ⟨a,b,ka,kb,qab⟩ := (zip k q).mp kq
      obtain ⟨j,_,h⟩ := np_total_l I digits (fx.bound_l ka).2 (ff.bound_l kb).2
      have e := fd.1.2 q j i (chart q a b j (fw.bound_l kq).2 qab h).1 qi
      exact ⟨a,b,ka,kb,e ▸ h⟩
    · rintro ⟨a,b,ka,kb,h⟩
      obtain ⟨q,qab⟩ := (I).total a b
      exact ⟨q,(zip k q).mpr ⟨a,b,ka,kb,qab⟩,(chart q a b i (typed ka kb qab) qab h).1⟩
  refine ⟨p,fn0_of_function_l K fp,rp,rec,(fn0_function_l K ff).1.1,fun k b => ⟨?_,?_⟩⟩
  · intro kb
    obtain ⟨a,aw,ka⟩ := fx.2.1 k (ff.bound_l kb).1
    obtain ⟨q,qab⟩ := (I).total a b
    obtain ⟨i,_,h⟩ := np_total_l I digits aw (ff.bound_l kb).2
    exact ⟨q,(zip k q).mpr ⟨a,b,ka,kb,qab⟩,(chart q a b i (typed ka kb qab) qab h).2⟩
  · rintro ⟨q,kq,qb⟩
    obtain ⟨a,b',ka,kb,qab⟩ := (zip k q).mp kq
    obtain ⟨i,_,h⟩ := np_total_l I digits (fx.bound_l ka).2 (ff.bound_l kb).2
    exact fh.1.2 q b' b (chart q a b' i (fw.bound_l kq).2 qab h).2 qb ▸ kb

private theorem kq_checked_projection_l {ω Q F C B₀ B₁ T₀ T₁ S₀ S₁ T N d h x : M.Domain}
    (hw : M.IsOmega ω) (prod : M.IsCartesianProduct I Q ω ω) (digits : Npair_d I ω N)
    (words : Fseq_space_d I ω Q F) (reals : Fseq_space_d I ω ω C)
    (fd : M.IsSetFunctionFromTo I d Q ω) (fh : M.IsSetFunctionFromTo I h Q ω)
    (chart : ∀ q a b i, M.mem q Q → KPair_d M q a b → Np_d I N a b i → Rd_entry_d q i d ∧ Rd_entry_d q b h)
    (sub₀ : M.MemberSubset B₀ C) (sub₁ : M.MemberSubset B₁ C)
    (nodes₀ : ∀ s, M.mem s T₀ ↔ M.mem s C ∧ Af_avoid_d B₀ s)
    (nodes₁ : ∀ s, M.mem s T₁ ↔ M.mem s C ∧ Af_avoid_d B₁ s)
    (p₀ : Tr_pull_d I h F T₀ S₀) (p₁ : Tr_pull_d I d F T₁ S₁)
    (meet : ∀ s, M.mem s T ↔ M.mem s S₀ ∧ M.mem s S₁)
    (fx : Fn0_d ω ω x) :
    Tp_projection_d I ω ω Q F T x ↔
      ∃ f p, Fn0_d ω ω f ∧ Fn0_d ω ω p ∧ Rp_d I N x f p ∧ Af_avoid_d B₀ f ∧ Af_avoid_d B₁ p := by
  have check {w f p : M.Domain} (fw : Fn0_d ω Q w)
      (rec : Fseq_recode_d I d w p) (col : Fseq_recode_d I h w f) :
      Branch_d F T w ↔ Af_avoid_d B₀ f ∧ Af_avoid_d B₁ p :=
    (tree_inter_branch_l meet).trans (and_congr
      ((p₀.branch_l I Z hw fh words reals (fn0_function_l K fw) col).trans (kq_avoid_branch_l nodes₀ sub₀))
      ((p₁.branch_l I Z hw fd words reals (fn0_function_l K fw) rec).trans (kq_avoid_branch_l nodes₁ sub₁)))
  refine (tp_zip_branch_l Z prod fx).trans ⟨?_,?_⟩
  · rintro ⟨f,w,ff,fw,zip,br⟩
    obtain ⟨p,fp,rp,rec,col⟩ := kq_zip_chart_l Z digits fw fx ff zip fd fh chart
    exact ⟨f,p,ff,fp,rp,(check fw rec col).mp br⟩
  · rintro ⟨f,p,ff,fp,rp,hf,hp⟩
    obtain ⟨w,fw,zip⟩ := td_zip_exists_l Z prod fx ff
    obtain ⟨q,fq,rq,rec,col⟩ := kq_zip_chart_l Z digits fw fx ff zip fd fh chart
    have eq := rp_unique_l I Z.1 rq rp
    subst q
    exact ⟨f,w,ff,fw,zip,(check fw rec col).mpr ⟨hf,hp⟩⟩

/-- 两组实际禁止词分别检查证书与逐点配对的列。二者同在一棵投影树中，
    并且在保留旧有限词的外模型中仍给出同一个判据。 -/
theorem kq_checked_tree_l {ω N C B₀ B₁ : M.Domain} (hw : M.IsOmega ω)
    (digits : Npair_d I ω N) (reals : Fseq_space_d I ω ω C)
    (sub₀ : M.MemberSubset B₀ C) (sub₁ : M.MemberSubset B₁ C) :
    ∃ Q F T, M.IsCartesianProduct I Q ω ω ∧ Fseq_space_d I ω Q F ∧ Tree_d F T ∧
      ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) → E.IsOmega (e ω) →
        ∀ x, Fn0_d (e ω) (e ω) x →
          (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e ω) (e Q) (e F) (e T) x ↔
            ∃ f p, Fn0_d (e ω) (e ω) f ∧ Fn0_d (e ω) (e ω) p ∧
              Rp_d (kp_pair_l (ZF.modelsKP ZE)) (e N) x f p ∧ Af_avoid_d (e B₀) f ∧ Af_avoid_d (e B₁) p) := by
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain ⟨F,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨d,fd,rd⟩ := np_encode_function_l Z digits prod
  obtain ⟨g,h,fg,fh,rh⟩ := cl_pair_maps_l Z prod
  obtain ⟨C₂,square⟩ := KP.kprod_exists_l K C C
  obtain ⟨T₀,R₀,n₀,ht₀,e₀⟩ := af_tree_exists_l Z.1 sep (ω := ω) (X := ω) (B := B₀) square
  obtain ⟨T₁,R₁,n₁,ht₁,e₁⟩ := af_tree_exists_l Z.1 sep (ω := ω) (X := ω) (B := B₁) square
  obtain ⟨S₀,p₀⟩ := tr_pull_exists_l I Z h F T₀
  obtain ⟨S₁,p₁⟩ := tr_pull_exists_l I Z d F T₁
  obtain ⟨T,meet⟩ := tree_inter_exists_l Z S₀ S₁
  refine ⟨Q,F,T,prod,words,tree_inter_l (p₀.tree_l I Z fh words reals ht₀)
    (p₁.tree_l I Z fd words reals ht₁) meet,?_⟩
  intro E ZE e ei ef hw' x fx
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  have en := image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1
  have ds := kq_digits_image_l Z ZE e ei ef digits
  have qE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef prod
  have fd' := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef fd
  have fh' := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef fh
  have chart q a b i (qQ : E.mem q (e Q)) (ab : KPair_d E q a b) (v : Np_d J (e N) a b i) :
      Rd_entry_d q i (e d) ∧ Rd_entry_d q b (e h) := by
    obtain ⟨q₀,hq,rfl⟩ := (ef Q q).mp qQ
    obtain ⟨a₀,aw,b₀,bw,code⟩ := (prod q₀).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E ab (image_kpair_l e ef code)
    obtain ⟨i₀,iw,old⟩ := np_total_l I digits aw bw
    obtain ⟨p,pc,pi⟩ := old
    have lift : Np_d J (e N) (e a₀) (e b₀) (e i₀) := ⟨e p,image_kpair_l e ef pc,(en p i₀ N).mp pi⟩
    have eq := np_unique_l J ds v lift
    exact ⟨eq.symm ▸ (en q₀ i₀ d).mp ((rd q₀ i₀).mpr ⟨hq,a₀,b₀,aw,bw,⟨p,pc,pi⟩,code⟩),
      (en q₀ b₀ h).mp (rh q₀ a₀ b₀ hq code).2⟩
  have meet' s : E.mem s (e T) ↔ E.mem s (e S₀) ∧ E.mem s (e S₁) := by
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := (ef T s).mp h
      exact ⟨mem.mpr ((meet u).mp hu).1,mem.mpr ((meet u).mp hu).2⟩
    · rintro ⟨a,b⟩
      obtain ⟨u,hu,rfl⟩ := (ef S₀ s).mp a
      exact mem.mpr ((meet u).mpr ⟨hu,mem.mp b⟩)
  exact kq_checked_projection_l ZE hw' qE ds (image_fseq_l Z ZE e ei ef hw hw' words)
    (image_fseq_l Z ZE e ei ef hw hw' reals) fd' fh' chart
    ((image_subset_iff_l e ei ef).mpr sub₀) ((image_subset_iff_l e ei ef).mpr sub₁)
    (af_tree_image_l Z.1 ZE.1 (I).total e ei ef n₀ e₀).1 (af_tree_image_l Z.1 ZE.1 (I).total e ei ef n₁ e₁).1
    (image_tree_pullback_l Z ZE e ei ef fh words p₀) (image_tree_pullback_l Z ZE e ei ef fd words p₁) meet' fx

end YesMetaZFC.SetTheory.Pmax
