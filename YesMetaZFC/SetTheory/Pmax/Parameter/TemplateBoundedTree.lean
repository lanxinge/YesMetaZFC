import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberTree

/-! # 有界公式的实际树及其外部精确解释 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

private theorem kq_tuple_image_l {E : Structure.{u}} (e : M.Domain → E.Domain)
    (full : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n : Nat} {w : Fin (n+1) → M.Domain} {q : M.Domain} (h : Rt_tuple_d w q) :
    Rt_tuple_d (e ∘ w) (e q) := by
  induction n generalizing q with
  | zero => exact congrArg e (show q = w 0 from h)
  | succ n ih =>
    obtain ⟨p,c,r⟩ := h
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
  obtain ⟨row,rowX,wr⟩ := p.grid.row_exists_l (I).total w
  obtain ⟨G,H,slot⟩ := kq_query_tables_l Z hw digits c.tag
  obtain ⟨L,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  let d₀ := kq_domain_rule_m ω c.V c.H p.dt c.D p.one
  let r₀ := kq_root_rule_m ω c.V c.H p.root row p.one
  let e₁ := kq_edge_rule_m ω c.D c.V c.H G H L N p.rt p.zero p.one
  have restricted q := (space q).trans (exists_congr fun l => and_congr_right fun _ =>
    ⟨fn0_of_function_l K,fn0_function_l K⟩)
  obtain ⟨B₀,s₀,_⟩ := af_rules_forbidden_exact_l Z.1 sep hw ord restricted (p.rules_m ++ [d₀,r₀])
  obtain ⟨B₁,s₁,_⟩ := af_rules_forbidden_exact_l Z.1 sep hw ord restricted [e₁]
  obtain ⟨Q,F,T,pair,words,tree,proj⟩ := kq_checked_tree_l Z hw digits space
    (fun a h => ((s₀ a).mp h).1) (fun a h => ((s₁ a).mp h).1)
  refine ⟨Q,F,T,pair,words,tree,?_⟩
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
  obtain ⟨g,gF,tables,readSlot⟩ := slot E ZE e ei ef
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
      obtain ⟨i,iw,s⟩ := kq_sample_exists_l (V := e c.V) (H := e c.H) (a := a) p'.zw
      obtain ⟨d,_,id⟩ := fx.2.1 i iw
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
    obtain ⟨pass,db,root⟩ := (check₀ ff).mp a₀
    obtain ⟨D,R,dw,db',er,ev⟩ := p'.read_l ZE ff pass w' wr'
    have eq : D = e c.D := ZE.1.eq_of_same_members _ _ fun a => ⟨fun h =>
      (db a (dw a h)).mp ((db' a (dw a h)).mpr h),fun h => (db' a (sub a h)).mp ((db a (sub a h)).mpr h)⟩
    have value := (ψread dw).mp (ev.mp root)
    subst D
    have pairs a b (aD : E.mem a (e c.D)) (bD : E.mem b (e c.D)) : Rd_entry_d a b R ↔ link a b := by
      obtain ⟨q,c⟩ := (J).total a b
      exact (from_edge er (sub a aD) (sub b bD) c).trans ((check₁ ff fy fp).mp a₁ a b aD bD q c)
    exact (c.truth_l Z ZE e ei ef hw hω v fv pairs φ closed bounded free).mp value
  · intro truth
    obtain ⟨R,_,read⟩ := kq_number_graph_l ZE (V := e c.V) (H := e c.H) (D := e c.D) t v
    have truth' := (c.truth_l Z ZE e ei ef hw hω v fv (fun a b ha hb =>
      (read a b).trans (and_iff_right ha |>.trans (and_iff_right hb))) φ closed bounded free).mpr truth
    obtain ⟨f,ff,pass,root,db,er⟩ := p'.cert_l ZE hω w' rowX' wr' ((ψread sub).mpr truth')
    obtain ⟨y,fy,fp⟩ := rp_exists_l J ZE digits' (fn0_function_l KE fx) (fn0_function_l KE ff)
    refine ⟨f,y,ff,fn0_of_function_l KE fy,fp,(check₀ ff).mpr ⟨pass,db,root⟩,
      (check₁ ff (fn0_of_function_l KE fy) fp).mpr ?_⟩
    intro a b aD bD q code
    exact (from_edge er (sub a aD) (sub b bD) code).symm.trans
      ((read a b).trans (and_iff_right aD |>.trans (and_iff_right bD)))

end YesMetaZFC.SetTheory.Pmax
