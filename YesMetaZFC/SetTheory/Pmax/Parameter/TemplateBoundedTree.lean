import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberEdgeRule
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix

section _merged_0_TemplateNumberTree
/-! # 禁止词的两列检查树及其实际投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
  obtain_dep ⟨p,fp,rec⟩ := ZF.fseq_compose_l I Z fd (fn0_function_l K fw)
  have typed {k a b q : M.Domain} (ka : Rd_entry_d k a x) (kb : Rd_entry_d k b f)
      (qab : KPair_d M q a b) := (fw.bound_l ((zip k q).mpr ⟨a,b,ka,kb,qab⟩)).2
  have rp : Rp_d I N x f p := by
    refine ⟨fp.1.1,fun k i => (rec.2 k i).trans ⟨?_,?_⟩⟩
    · rintro ⟨q,kq,qi⟩
      obtain_dep ⟨a,b,ka,kb,qab⟩ := (zip k q).mp kq
      obtain_dep ⟨j,_,h⟩ := np_total_l I digits (fx.bound_l ka).2 (ff.bound_l kb).2
      have e := fd.1.2 q j i (chart q a b j (fw.bound_l kq).2 qab h).1 qi
      exact ⟨a,b,ka,kb,e ▸ h⟩
    · rintro ⟨a,b,ka,kb,h⟩
      obtain_dep ⟨q,qab⟩ := (I).total a b
      exact ⟨q,(zip k q).mpr ⟨a,b,ka,kb,qab⟩,(chart q a b i (typed ka kb qab) qab h).1⟩
  refine_pack ⟨p,fn0_of_function_l K fp,rp,rec,(fn0_function_l K ff).1.1,fun k b => ⟨?_,?_⟩⟩
  · intro kb
    obtain_dep ⟨a,aw,ka⟩ := fx.2.1 k (ff.bound_l kb).1
    obtain_dep ⟨q,qab⟩ := (I).total a b
    obtain_dep ⟨i,_,h⟩ := np_total_l I digits aw (ff.bound_l kb).2
    exact ⟨q,(zip k q).mpr ⟨a,b,ka,kb,qab⟩,(chart q a b i (typed ka kb qab) qab h).2⟩
  · rintro ⟨q,kq,qb⟩
    obtain_dep ⟨a,b',ka,kb,qab⟩ := (zip k q).mp kq
    obtain_dep ⟨i,_,h⟩ := np_total_l I digits (fx.bound_l ka).2 (ff.bound_l kb).2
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
    obtain_dep ⟨p,fp,rp,rec,col⟩ := kq_zip_chart_l Z digits fw fx ff zip fd fh chart
    exact_pack ⟨f,p,ff,fp,rp,(check fw rec col).mp br⟩
  · rintro ⟨f,p,ff,fp,rp,hf,hp⟩
    obtain_dep ⟨w,fw,zip⟩ := td_zip_exists_l Z prod fx ff
    obtain_dep ⟨q,fq,rq,rec,col⟩ := kq_zip_chart_l Z digits fw fx ff zip fd fh chart
    have eq := rp_unique_l I Z.1 rq rp
    subst q
    exact_pack ⟨f,w,ff,fw,zip,(check fw rec col).mpr ⟨hf,hp⟩⟩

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
  obtain_dep ⟨Q,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨F,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain_dep ⟨d,fd,rd⟩ := np_encode_function_l Z digits prod
  obtain_dep ⟨g,h,fg,fh,rh⟩ := cl_pair_maps_l Z prod
  obtain ⟨C₂,square⟩ := KP.kprod_exists_l K C C
  obtain_dep ⟨T₀,R₀,n₀,ht₀,e₀⟩ := af_tree_exists_l Z.1 sep (ω := ω) (X := ω) (B := B₀) square
  obtain_dep ⟨T₁,R₁,n₁,ht₁,e₁⟩ := af_tree_exists_l Z.1 sep (ω := ω) (X := ω) (B := B₁) square
  obtain ⟨S₀,p₀⟩ := tr_pull_exists_l I Z h F T₀
  obtain ⟨S₁,p₁⟩ := tr_pull_exists_l I Z d F T₁
  obtain_dep ⟨T,meet⟩ := tree_inter_exists_l Z S₀ S₁
  refine_pack ⟨Q,F,T,prod,words,tree_inter_l (p₀.tree_l I Z fh words reals ht₀)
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
    obtain_dep ⟨a₀,aw,b₀,bw,code⟩ := (prod q₀).mp hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E ab (image_kpair_l e ef code)
    obtain_dep ⟨i₀,iw,old⟩ := np_total_l I digits aw bw
    obtain_dep ⟨p,pc,pi⟩ := old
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
end _merged_0_TemplateNumberTree

section _merged_1_TemplateBoundedTree
/-! # 有界公式的实际树及其外部精确解释 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem kq_tuple_image_l {E : Structure.{u}} (e : M.Domain → E.Domain)
    (full : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n : Nat} {w : Fin (n+1) → M.Domain} {q : M.Domain} (h : Rt_tuple_d w q) :
    Rt_tuple_d (e ∘ w) (e q) := by
  induction n generalizing q with
  | zero => exact congrArg e (show q = w 0 from h)
  | succ n ih =>
    obtain_dep ⟨p,c,r⟩ := h
    exact ⟨e p,image_kpair_l e full c,ih r⟩

/-- 在地面构造一棵实际检查树。在外部，整枝的存在恰好等于原有界公式
    在同一参数列上的真值，输入实数和证书都可以是新增的。 -/
theorem kq_bounded_tree_l {ω N C : M.Domain} (hw : M.IsOmega ω) (digits : Npair_d I ω N)
    (space : Fseq_space_d I ω ω C) {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed) (bounded : φ.IsDelta0) :
    ∃ Q F T, M.IsCartesianProduct I Q ω ω ∧ Fseq_space_d I ω Q F ∧ Tree_d F T ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) → E.IsOmega (e ω) →
        ∀ (v : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) v x →
          ∀ free, (Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e ω) (e Q) (e F) (e T) x ↔
            Formula.satisfies ⟨v,fun _ => free⟩ φ) := by
  have sep : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have ord := hw.isOrdinal K
  let ψ := nr_compile_m φ closed
  obtain ⟨c⟩ := kq_num_domain_l CM hw digits n
  obtain ⟨p⟩ := kq_num_program_l Z c hw ψ
  have tw i : M.mem (c.tag i) ω := c.numeric _ ((c.cover _).mpr (.inr ⟨i,rfl⟩))
  let w : Rt_env ω n := Fin.lastCases ⟨p.zero,p.zw⟩ (fun i => ⟨c.tag i,tw i⟩)
  obtain_dep ⟨row,rowX,wr⟩ := p.grid.row_exists_l (I).total w
  obtain_dep ⟨G,H,slot⟩ := kq_query_tables_l Z hw digits c.tag
  obtain_dep ⟨L,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  let d₀ := kq_domain_rule_m ω c.V c.H p.dt c.D p.one
  let r₀ := kq_root_rule_m ω c.V c.H p.root row p.one
  let e₁ := kq_edge_rule_m ω c.D c.V c.H G H L N p.rt p.zero p.one
  have restricted q := (space q).trans (exists_congr fun l => and_congr_right fun _ =>
    ⟨fn0_of_function_l K,fn0_function_l K⟩)
  obtain_dep ⟨B₀,s₀,_⟩ := af_rules_forbidden_exact_l Z.1 sep hw ord restricted (p.rules_m ++ [d₀,r₀])
  obtain_dep ⟨B₁,s₁,_⟩ := af_rules_forbidden_exact_l Z.1 sep hw ord restricted [e₁]
  obtain_dep ⟨Q,F,T,pair,words,tree,proj⟩ := kq_checked_tree_l Z hw digits space
    (fun a h => ((s₀ a).mp h).1) (fun a h => ((s₁ a).mp h).1)
  refine_pack ⟨Q,F,T,pair,words,tree,?_⟩
  intro E ZE e ei ef hω v x raw free
  let KE := ZF.modelsKP ZE
  let J := kp_pair_l KE
  let p' := p.image_m Z ZE e ei ef
  have mem {a b : M.Domain} := image_member_l e ei ef (a := a) (b := b)
  have sep' : Sep0_schema_d E := Sep_schema_d.bounded_l (ZF.separates_l ZE)
  have ord' := hω.isOrdinal KE
  have sub := (image_subset_iff_l e ei ef).mpr c.numeric
  let t := e ∘ c.tag
  let w' : Rt_env (e ω) n := fun i => ⟨e (w i).val,mem.mpr (w i).property⟩
  have wr' : Rt_tuple_d (fun i => (w' i).val) (e row) := kq_tuple_image_l e ef wr
  have rowX' : E.mem (e row) (p'.X n) := mem.mpr rowX
  have ψread {D R : E.Domain} (h : E.MemberSubset D (e ω)) :
      nr_eval_d (e ω) D R ψ w' ↔ Rr_denote_d J D R φ t := by
    have eq : (fun i => (w' i.castSucc).val) = t := by
      funext i
      simp only [w',w,t,Fin.lastCases_castSucc,Function.comp_apply]
    change ψ.denote _ _ _ (fun i => (w' i.castSucc).val) ↔ _
    rw [eq]
    exact nr_compile_sat_l J h φ closed t
  have src := image_fseq_l Z ZE e ei ef hw hω space
  have restricted' q := (src q).trans (exists_congr fun l => and_congr_right fun _ =>
    ⟨fn0_of_function_l KE,fn0_function_l KE⟩)
  let d₀' := kq_domain_rule_m (e ω) (e c.V) (e c.H) p'.dt (e c.D) p'.one
  let r₀' := kq_root_rule_m (e ω) (e c.V) (e c.H) p'.root (e row) p'.one
  let e₁' := kq_edge_rule_m (e ω) (e c.D) (e c.V) (e c.H) (e G) (e H) (e L) (e N) p'.rt p'.zero p'.one
  have eqp : p.rules_m.map (Af_rule.image_m e) = p'.rules_m :=
    nr_program_image_l e ω c.V c.H p.one p.dt p.rt p.X ψ p.root p.tags
  have re₀ : (p.rules_m ++ [d₀,r₀]).map (Af_rule.image_m e) = p'.rules_m ++ [d₀',r₀'] := by
    simp only [List.map_append,List.map_cons,List.map_nil,eqp,d₀,r₀,d₀',r₀',kq_domain_rule_image_l,kq_root_rule_image_l]
    rfl
  have re₁ : [e₁].map (Af_rule.image_m e) = [e₁'] := by
    simp only [List.map_cons,List.map_nil,e₁,e₁',kq_edge_rule_image_l]
    rfl
  have s₀' := af_forbidden_spec_image_l Z.1 ZE.1 e ei ef s₀
  have s₁' := af_forbidden_spec_image_l Z.1 ZE.1 e ei ef s₁
  rw [re₀] at s₀'
  rw [re₁] at s₁'
  have check₀ {f : E.Domain} (ff : Fn0_d (e ω) (e ω) f) :
      Af_avoid_d (e B₀) f ↔ (∀ a ∈ p'.rules_m, ¬ a.reject_d f) ∧
        Nr_bits_read_d (e c.V) (e c.H) f p'.one (e ω) p'.dt (e c.D) ∧
        Nr_tag_value_d (e c.V) (e c.H) f p'.root (e row) p'.one := by
    refine (af_rules_avoid_l ZE.1 sep' hω ord' restricted' s₀' ff).trans ?_
    simpa only [List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] using
      (and_congr Iff.rfl (and_congr
        (kq_domain_rule_test_l ZE p'.num p'.iso ff (fun a r aw h => p'.keys _ _ _ (p'.tag_mem _ (.head _))
          (p'.naturals a aw) h))
        (kq_root_rule_test_l ZE p'.num p'.iso ff (fun r h => p'.keys _ _ _ (p'.tag_mem _ (.tail _ (.tail _
          (Nr_trace.root_tag_l ψ p'.root p'.tags)))) (p'.rows n _ rowX') h))))
  let link a b : Prop := Kq_old_link_d (e c.V) (e c.H) a b ∨
    ∃ i, b = t i ∧ Kq_slot_link_d (e c.V) (e c.H) (v i) a
  obtain_dep ⟨g,gF,tables,readSlot⟩ := slot E ZE e ei ef
  have prod' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef prod
  have digits' := kq_digits_image_l Z ZE e ei ef digits
  have fx := raw.real_l.1
  have fv := raw.real_l.2
  have fh := image_function_l (hEN := ZE.1) (hPN := KP.exists_pair KE) e ei ef c.decode.1.1
  have check₁ {f y : E.Domain} (ff : Fn0_d (e ω) (e ω) f) (fy : Fn0_d (e ω) (e ω) y)
      (pair : Rp_d J (e N) x f y) :
      Af_avoid_d (e B₁) y ↔ ∀ a b, E.mem a (e c.D) → E.mem b (e c.D) → ∀ q, KPair_d E q a b →
        (Nr_tag_value_d (e c.V) (e c.H) f p'.rt q p'.one ↔ link a b) := by
    have law := kq_edge_rule_test_l ZE (G := e G) (F := e H) (t := p'.rt) (o := p'.zero) (one := p'.one)
      sub prod' digits' p'.num p'.iso (fun a b q r aw bw code tag => by
        have qV := p'.rows 1 q ((p'.grid.step 0 q).mpr ⟨a,aw,b,p'.grid.start.symm ▸ bw,code⟩)
        exact ⟨qV,p'.keys _ _ _ (p'.tag_mem _ (.tail _ (.head _))) qV tag⟩) fx ff pair
    have basic := (af_rules_avoid_l ZE.1 sep' hω ord' restricted' s₁' fy).trans
      (List.forall_mem_singleton.trans law)
    have query {a b i d} (s : Kq_sample_d (e ω) (e c.V) (e c.H) p'.zero a i) (id : Rd_entry_d i d x) :
        Kq_expected_d (e ω) (e c.V) (e c.H) (e G) (e H) a b d ↔ link a b :=
      kq_expected_read_l ZE fh.1 fx fv (readSlot v x raw) gF tables s id
    refine basic.trans ⟨?_,?_⟩
    · intro h a b aD bD q code
      obtain_dep ⟨i,iw,s⟩ := kq_sample_exists_l (V := e c.V) (H := e c.H) (a := a) p'.zw
      obtain_dep ⟨d,_,id⟩ := fx.2.1 i iw
      exact (h a b aD bD q code i d s id).trans (query s id)
    · exact fun h a b aD bD q code i d s id => (h a b aD bD q code).trans (query s id).symm
  have from_edge {R f : E.Domain} (er : Nr_bits_read_d (e c.V) (e c.H) f p'.one (p'.X 1) p'.rt R)
      {a b q : E.Domain} (aw : E.mem a (e ω)) (bw : E.mem b (e ω)) (code : KPair_d E q a b) :
      Rd_entry_d a b R ↔ Nr_tag_value_d (e c.V) (e c.H) f p'.rt q p'.one := by
    have qX := (p'.grid.step 0 q).mpr ⟨a,aw,b,p'.grid.start.symm ▸ bw,code⟩
    refine ⟨fun ⟨q',c,h⟩ => (er q qX).mpr (kpair_unique_l E ZE.1 c code ▸ h),
      fun h => ⟨q,code,(er q qX).mp h⟩⟩
  refine (proj E ZE e ei ef hω x fx).trans ⟨?_,?_⟩
  · rintro ⟨f,y,ff,fy,fp,a₀,a₁⟩
    obtain_dep ⟨pass,db,root⟩ := (check₀ ff).mp a₀
    obtain_dep ⟨D,R,dw,db',er,ev⟩ := p'.read_l ZE ff pass w' wr'
    have eq : D = e c.D := ZE.1.eq_of_same_members _ _ fun a => ⟨fun h =>
      (db a (dw a h)).mp ((db' a (dw a h)).mpr h),fun h => (db' a (sub a h)).mp ((db a (sub a h)).mpr h)⟩
    have value := (ψread dw).mp (ev.mp root)
    subst D
    have pairs a b (aD : E.mem a (e c.D)) (bD : E.mem b (e c.D)) : Rd_entry_d a b R ↔ link a b := by
      obtain_dep ⟨q,c⟩ := (J).total a b
      exact (from_edge er (sub a aD) (sub b bD) c).trans ((check₁ ff fy fp).mp a₁ a b aD bD q c)
    exact (c.truth_l Z ZE e ei ef hw hω v fv pairs φ closed bounded free).mp value
  · intro truth
    obtain_dep ⟨R,_,read⟩ := kq_number_graph_l ZE (V := e c.V) (H := e c.H) (D := e c.D) t v
    have truth' := (c.truth_l Z ZE e ei ef hw hω v fv (fun a b ha hb =>
      (read a b).trans (and_iff_right ha |>.trans (and_iff_right hb))) φ closed bounded free).mpr truth
    obtain_dep ⟨f,ff,pass,root,db,er⟩ := p'.cert_l ZE hω w' rowX' wr' ((ψread sub).mpr truth')
    obtain_dep ⟨y,fy,fp⟩ := rp_exists_l J ZE digits' (fn0_function_l KE fx) (fn0_function_l KE ff)
    refine_pack ⟨f,y,ff,fn0_of_function_l KE fy,fp,(check₀ ff).mpr ⟨pass,db,root⟩,
      (check₁ ff (fn0_of_function_l KE fy) fp).mpr ?_⟩
    intro a b aD bD q code
    exact (from_edge er (sub a aD) (sub b bD) code).symm.trans
      ((read a b).trans (and_iff_right aD |>.trans (and_iff_right bD)))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateBoundedTree
