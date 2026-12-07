import YesMetaZFC.Model.SetTheory.EM.RelativeWitness
import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.Model.SetTheory.EM.StandardDecode

section _merged_0_RealizationComparison
/-! # 外部嵌套项在实际内部平坦项域中的同值实现 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 标准嵌套项压成一个实际公式。求默认值用的参数也必须来自原种子。 -/
theorem bq_flat_def_l (z : M.Models ZF) {ω κ c X R B L V C S T D K C₀ T₀ P A F : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X B V C₀ T₀ P A F)
    (bv : M.MemberSubset B V) (lv : M.MemberSubset L V)
    {nx : Nonempty {x // M.mem x X}} {n} (ψ : UnarySchema n)
    (p : Fin n → (rt_model_l X nx).Domain)
    (support : ∀ j, M.mem (p j).val B ∨ M.mem (p j).val L)
    (unique : ∀ f y, ψ.denote ⟨p,f⟩ y ↔ y = (⟨B,weak.point⟩ : (rt_model_l X nx).Domain))
    (s : Bq_term_m (kp_pair_l (ZF.modelsKP z)) ω B κ T L) {x : M.Domain}
    (value : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K bp_seed_l
      (St_realize_m (kp_pair_l (ZF.modelsKP z)) s.val) x) :
    ∃ t, Rd_entry_d t x F ∧ ∃ l p, KPair_d M t l p ∧
      ∀ i y, Rd_entry_d i y p → M.mem y B ∨ M.mem y L := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let N₀ := smdl_structure_l I (R := R) source.1.2.1
  let N := rt_model_l X nx
  let u : N.Domain := ⟨B,weak.point⟩
  obtain_dep ⟨b,r,_,cover,_,t,_,et,_⟩ := wt_common_parameters_l z.1 ord s.val s.val
  let d := b.length + r.length
  let m := d + n
  let a (i : Fin d) := bp_seed_l (wt_parameter_gen_l b r i)
  have av i : M.mem (a i) B ∨ M.mem (a i) L := by
    refine Fin.addCases (fun j => Or.inr ?_) (fun j => Or.inl ?_) i
    · simpa only [a,wt_parameter_gen_l,Fin.addCases_left,bp_seed_l,Sum.elim_inr] using
        s.property _ (((cover _).mp (List.get_mem b j)).elim id id)
    · simpa only [a,wt_parameter_gen_l,Fin.addCases_right,bp_seed_l,Sum.elim_inl] using (r.get j).property
  have aX i : M.mem (a i) X := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [a,wt_parameter_gen_l,Fin.addCases_left,bp_seed_l,Sum.elim_inr] using hκX _ (b.get j).property
    · simpa only [a,wt_parameter_gen_l,Fin.addCases_right,bp_seed_l,Sum.elim_inl] using hBX _ (r.get j).property
  let ps : Fin m → N.Domain := Fin.addCases (motive := fun _ => N.Domain) (fun i => ⟨a i,aX i⟩) p
  have psl (i : Fin d) : ps (i.castAdd n) = (⟨a i,aX i⟩ : N.Domain) :=
    Fin.addCases_left (motive := fun _ => N.Domain) i
  have psr (j : Fin n) : ps (j.natAdd d) = p j :=
    Fin.addCases_right (motive := fun _ => N.Domain) j
  have pv (i : Fin m) : M.mem (ps i).val B ∨ M.mem (ps i).val L := Fin.addCases
    (fun i => by rw [psl]; exact av i)
    (fun j => by rw [psr]; exact support j) i
  have old : Wt_eval_d I K bp_seed_l (St_realize_m I (wt_parameters_expand_l b r t)) x := et.symm ▸ value
  have prev : Wt_eval_d I K a (St_realize_m I t) x :=
    (st_eval_rename_l I z.1 weak.graph.1 (wt_parameter_gen_l b r) bp_seed_l t x).mp old
  have xX := wt_eval_bound_l I weak.graph a aX prev
  let x₀ : N.Domain := ⟨x,xX⟩
  let v (i : Fin d) : Term (m+1+1) := .bound (i.castAdd n).castSucc.succ
  let q (j : Fin n) : Term (m+1+1) := .bound (j.natAdd d).castSucc.succ
  let out : Term (m+1+1) := .bound (Fin.last m).succ
  let inner := st_term_m I t v .newest out
  let φ₀ : Formula 1 (m+1) := .existsE (.conj (pred_m ψ q .newest) (pure_raise_m inner))
  let φ := source_core_l φ₀
  have fc : φ.FreeClosed := source_core_closed_l φ₀
    ⟨pred_m_freeClosed ψ q .newest (fun _ => rfl) rfl,
      pure_raise_closed_l _ (st_term_closed_l I t v .newest out (fun _ => rfl) rfl rfl)⟩
  obtain_dep ⟨f,i,code⟩ := st_code_exists_l I z hw φ fc
  obtain ⟨p₀,fp⟩ := wt_seq_exists_l I kp (fun j => (ps j).val)
  obtain_dep ⟨k,nk⟩ := num_exists_l kp m
  have fs := fp.function_l I kp nk (fun j => (pv j).elim (bv _) (lv _))
  have hP := (flat.params p₀).mpr ⟨k,num_mem_l z.1 hw nk,fs⟩
  have iω : M.mem i ω := by
    obtain_dep ⟨_,_,_,_,_,_,iN,_⟩ := code
    exact num_mem_l z.1 hw iN
  have fC : M.mem f C₀ := (flat.codes f).mpr (by
    obtain_dep ⟨l,G,k,_,hf,_,_,_⟩ := code
    exact ⟨l,G,k,hf⟩)
  have ext := smem_ext_l I source.1 source.2 tr z.1
  have read (y : N.Domain) :
      St_pred_d (N := N₀) φ (fun _ => u) ps y ↔ Wt_eval_d I K a (St_realize_m I t) y.val := by
    let ρ : Env N (m+1) := St_env_m (fun _ => u) ps y
    have ib (w : N.Domain) : Formula.satisfies (ρ.push w) (pred_m ψ q .newest) ↔ w = u := by
      rw [pred_sat_l]
      have args : (fun j => (q j).eval (ρ.push w)) = p := by
        funext j
        change Fin.lastCases (motive := fun _ => N.Domain) y ps (j.natAdd d).castSucc = p j
        rw [Fin.lastCases_castSucc,psr]
      rw [args]
      exact unique _ w
    have into : Formula.satisfies (ρ.push u) (pure_raise_m inner) ↔
        Wt_eval_d I K a (St_realize_m I t) y.val := by
      let τ : Env N₀ (m+1+1) := ⟨(ρ.push u).bound,fun _ => u⟩
      have params : (fun i => ((v i).eval τ).val) = a := by
        funext i
        change (Fin.lastCases (motive := fun _ => N.Domain) y ps (i.castAdd n).castSucc).val = a i
        rw [Fin.lastCases_castSucc,psl]
      have final : out.eval τ = y := Fin.lastCases_last (motive := fun _ => N.Domain) (last := y) (cast := ps)
      exact (smem_formula_l I source nx (pure_raise_m inner) (ρ.push u)).trans
        ((pure_raise_sat_l inner τ).trans (by
          have h := st_term_sat_l I z hw source.1 (⟨B,weak.point⟩ : N₀.Domain) weak ext t τ v .newest out rfl
          rw [params,final] at h
          exact h))
    have strip : Formula.satisfies ρ φ₀ ↔ Wt_eval_d I K a (St_realize_m I t) y.val := by
      simp only [φ₀,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff]
      refine ⟨?_,fun h => ⟨u,(ib u).mpr rfl,into.mpr h⟩⟩
      rintro ⟨s,hs,sat⟩
      obtain rfl := (ib s).mp hs
      exact into.mp sat
    exact (source_core_sat_l φ₀ (⟨ρ.bound,ρ.free⟩ : Env N₀ (m+1))).trans
      ((smem_formula_l I source nx φ₀ ρ).symm.trans strip)
  let u₀ : N₀.Domain := ⟨B,weak.point⟩
  have su : St_unique_d (N := N₀) φ (fun _ => u₀) ps x₀ := ⟨(read x₀).mpr prev,fun y hy =>
    Subtype.ext (wt_eval_unique_l I z.1 weak.graph.1 a (St_realize_m I t) ((read y).mp hy) prev)⟩
  have pad := st_pad_self_l u₀ (ps : Fin m → N₀.Domain)
  have val := (code.unique_l I z hw source.1 u₀ x₀ ps (fun _ => u₀) fp).mpr (pad.symm ▸ su)
  obtain_dep ⟨l,fl⟩ := I.total f i
  obtain ⟨t₀,lt⟩ := I.total l p₀
  have ht := (flat.domain t₀).mpr ⟨l,(flat.labels l).mpr ⟨f,fC,i,iω,fl⟩,p₀,hP,lt⟩
  refine_pack ⟨t₀,(flat.values t₀ x).mpr ⟨ht,f,i,l,p₀,fl,lt,Or.inl val⟩,l,p₀,lt,?_⟩
  intro i y iy
  obtain ⟨j,_,rfl⟩ := (fp.entries i y).mp iy
  exact pv j

/-- 全实数种子的默认值由自然数函数空间的唯一性恢复。 -/
theorem bq_flat_l (z : M.Models ZF) {ω κ c X R B L V C S T D K C₀ T₀ P A F : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (tr : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c X B V C₀ T₀ P A F)
    (bv : M.MemberSubset B V) (lv : M.MemberSubset L V)
    (ωX : M.mem ω X) {nx : Nonempty {x // M.mem x X}} (native : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP native)) (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,weak.point⟩)
    (s : Bq_term_m (kp_pair_l (ZF.modelsKP z)) ω B κ T L) {x : M.Domain}
    (value : Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K bp_seed_l
      (St_realize_m (kp_pair_l (ZF.modelsKP z)) s.val) x) :
    ∃ t, Rd_entry_d t x F ∧ ∃ l p, KPair_d M t l p ∧
      ∀ i y, Rd_entry_d i y p → M.mem y B ∨ M.mem y L := by
  let N := rt_model_l X nx
  let u : N.Domain := ⟨B,weak.point⟩
  let w : N.Domain := ⟨ω,ωX⟩
  let ψ : UnarySchema 0 := {code := closedₛ .existsE (.conj (Formula.isOmega .newest)
    (Formula.isFunctionSpace kpair_convention_l (.bound 1) .newest .newest))}
  refine bq_flat_def_l z hw ord source tr hκX hBX weak flat bv lv (nx := nx) ψ Fin.elim0 (fun j => Fin.elim0 j) ?_ s value
  intro f y
  have sat : ψ.denote (⟨Fin.elim0,f⟩ : Env N 0) y ↔
      ∃ b, N.IsOmega b ∧ ∀ x, N.mem x y ↔ N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) x b b := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_isOmega_iff,Formula.satisfies_isFunctionSpace_iff (kp_pair_l (ZF.modelsKP native)) native.1]
    rfl
  refine sat.trans ⟨?_,fun eq => eq.symm ▸ ⟨w,space.1,space.2⟩⟩
  rintro ⟨b,ob,h⟩
  have e : b = w := native.1.eq_of_same_members b w (fun t => ⟨ob.2 w space.1.1 t,space.1.2 b ob.1 t⟩)
  subst b
  exact native.1.eq_of_same_members y u (fun x => (h x).trans (space.2 x).symm)

end YesMetaZFC.SetTheory.Internal
end _merged_0_RealizationComparison

section _merged_1_ReverseRealization
/-! # 实际平坦项值的反向实现 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

private theorem st_value_app_l {ω c X R u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (source : Smdl_d I c X R) (weak : Wsk_d I ω c X u C S T D K)
    {G : Type v} {n : Nat} {φ : Formula 0 (n+1)} (closed : φ.FreeClosed) :
    let N := smdl_structure_l I (R := R) source.2.1
    let d : N.Domain := ⟨u,weak.point⟩
    ∃ l : St_label_m I ω T, ∀ (seed : G → M.Domain) (t : Fin n → Wt_term_m G (St_label_m I ω T))
      (p : Fin n → N.Domain) (x : N.Domain),
      (∀ i, Wt_eval_d I K seed (St_realize_m I (t i)) (p i).val) →
      St_value_d φ (fun _ => d) p d x → Wt_eval_d I K seed (St_realize_m I (.app l n t)) x.val := by
  obtain_dep ⟨⟨d,ψ,fc,l,raw⟩,arity,same⟩ := st_label_exists_l I z hw weak φ closed
  change d = n at arity
  subst d
  change HEq ψ φ at same
  cases same
  obtain_dep ⟨a,i,li,code⟩ := raw
  refine ⟨⟨n,φ,fc,l,a,i,li,code⟩,?_⟩
  intro seed t p x values value
  obtain_dep ⟨s,seq⟩ := wt_seq_exists_l I (ZF.modelsKP z) (fun j => (p j).val)
  obtain_dep ⟨k,hk⟩ := num_exists_l (ZF.modelsKP z) n
  obtain_dep ⟨q,lq⟩ := (kp_pair_l (ZF.modelsKP z)).total l.val s
  have hs := (weak.params s).mpr ⟨k,num_mem_l z.1 hw hk,seq.function_l I (ZF.modelsKP z) hk
    (fun j => (p j).property)⟩
  have hq := (weak.domain q).mpr ⟨l.val,l.property,s,hs,lq⟩
  have pad := st_pad_self_l (⟨u,weak.point⟩ : (smdl_structure_l I (R := R) source.2.1).Domain) p
  have vx := (code.value_l I z hw source ⟨u,weak.point⟩ x p (fun _ => ⟨u,weak.point⟩) seq).mpr
    (pad.symm ▸ value)
  exact_pack ⟨fun j => (p j).val,s,q,values,seq,lq,
    (weak.spec q x.val).mpr ⟨hq,a,i,l.val,s,li,lq,vx⟩⟩

/-- 平坦公式码在给定标准元数上只需反编译一次。所得公式同时读取所有参数图，
    因此更换不可分辨元赋值时仍使用同一标准 Skolem 运算。 -/
private theorem st_wsk_template_l {ω c X R B a i n l F k : M.Domain} {m r : Nat}
    (hw : M.IsOmega ω) (source : Smem_d I c X R) (tr : M.TransitiveSet X) (hB : M.mem B X)
    (form : Sformula_d I ω a l F k) (hi : M.mem i ω) (nm : Num_d m n) (kr : Num_d r k) :
    let N := smdl_structure_l I (R := R) source.1.2.1
    let u : N.Domain := ⟨B,hB⟩
    ∃ φ : Formula 0 (m+2), φ.FreeClosed ∧
      ∀ (p : Fin m → N.Domain) {s}, Wt_seq_d I (fun j => (p j).val) s → ∀ y : N.Domain,
        Wsk_value_d I ω c X B a i s y.val ↔ St_value_d φ (fun _ => u) (Fin.lastCases u p) u y := by
  classical
  let kp := ZF.modelsKP z
  let N := smdl_structure_l I (R := R) source.1.2.1
  let u : N.Domain := ⟨B,hB⟩
  let v (j : M.Domain) : Term (m+2) :=
    if j = i then .bound (Fin.last (m+1))
    else if hj : M.mem j n then .bound (Classical.choose ((wt_num_members_l z.1 nm j).mp hj)).castSucc.castSucc
    else .bound (Fin.last m).castSucc
  have vc j : (v j).freeSupport = [] := by by_cases h : j = i <;> by_cases b : M.mem j n <;> simp [v,h,b]
  obtain_dep ⟨φ,fc,read⟩ := ssat_standard_l I z form.2.1 form.2.2 kr v vc
  obtain_dep ⟨E,H,_,hE,hH,_,_,_,_⟩ := smdl_table_l I z source.1 form
  have decode := read source.1 (smem_ext_l I source.1 source.2 tr z.1) hE hH
  refine ⟨φ,fc,?_⟩
  intro p s seq
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  have fs := seq.function_l I kp nm (fun j => (p j).property)
  obtain_dep ⟨f,hf,ff⟩ := senv_fill_exists_l I z (ω := ω) fs hB
  have pred (y : N.Domain) : Ssk_wit_d I ω c X B a i s y.val ↔ St_pred_d φ (fun _ => u) w y := by
    obtain_dep ⟨g,hg,fg⟩ := senv_update_exists_l I z ff hi y.property
    let ρ := St_env_m (fun _ => u) w y
    refine (ssk_wit_decode_l I z.1 (num_mem_l z.1 hw nm) fs hf hg).trans ((satisfies_decode_l I z.1 source.1 form hE).trans
      (decode ρ g ((hE g).mpr fg) ?_))
    intro j hj
    by_cases e : j = i
    · have ev : (v j).eval ρ = y := by
        simp only [v,ite_eq_left e]
        exact Fin.lastCases_last (motive := fun _ => N.Domain) (last := y) (cast := w)
      exact (hg.2 j _).mpr (Or.inl ⟨e,congrArg Subtype.val ev⟩)
    · refine (hg.2 j _).mpr (Or.inr ⟨e,(hf.2 j _).mpr ⟨hj,?_⟩⟩)
      by_cases hn : M.mem j n
      · let q := Classical.choose ((wt_num_members_l z.1 nm j).mp hn)
        have ev : ((v j).eval ρ).val = (p q).val := by
          simp only [v,ite_eq_right e,dite_eq_left hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w q.castSucc.castSucc).val = (p q).val
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := u) (cast := p) q)
        exact Or.inl ⟨hn,(seq.entries j _).mpr ⟨q,Classical.choose_spec ((wt_num_members_l z.1 nm j).mp hn),ev.symm⟩⟩
      · have ev : ((v j).eval ρ).val = B := by
          simp only [v,ite_eq_right e,dite_eq_right hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w (Fin.last m).castSucc).val = B
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_last (motive := fun _ => N.Domain) (last := u) (cast := p))
        exact Or.inr ⟨hn,ev⟩
  have unique (y : N.Domain) : Wsk_unique_d I ω c X B a i s y.val ↔ St_unique_d φ (fun _ => u) w y :=
    ⟨fun h => ⟨(pred y).mp h.2.1,fun b hb => Subtype.ext (h.2.2 b.val b.property ((pred b).mpr hb))⟩,
     fun h => ⟨y.property,(pred y).mpr h.1,fun b hb h_b => congrArg Subtype.val (h.2 ⟨b,hb⟩ ((pred ⟨b,hb⟩).mp h_b))⟩⟩
  have eu : (∃ y, Wsk_unique_d I ω c X B a i s y) ↔ ∃ y, St_unique_d φ (fun _ => u) w y :=
    ⟨fun ⟨y,hy⟩ => ⟨⟨y,hy.1⟩,(unique ⟨y,hy.1⟩).mp hy⟩,fun ⟨y,hy⟩ => ⟨y.val,(unique y).mpr hy⟩⟩
  intro y
  have same : y.val = B ↔ y = u := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact or_congr (unique y) (and_congr (not_congr eu) same)

/-- 一个固定的平坦公式算子在两侧可使用同一个嵌套项。标签与默认值节点在
    给定序数赋值前选定，随后所有参数图都按同一项计算。 -/
theorem st_wsk_term_l {ω c X R B a i n l F k C S T D K : M.Domain} {m r : Nat} {G : Type v}
    (hw : M.IsOmega ω) (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d I ω c X B C S T D K)
    (form : Sformula_d I ω a l F k) (hi : M.mem i ω) (nm : Num_d m n) (kr : Num_d r k) :
    ∃ d t : St_label_m I ω T, ∀ (ρ : G → M.Domain) (b : Fin m → G)
      (_bX : ∀ j, M.mem (ρ (b j)) X) {s x}, M.mem x X → Wt_seq_d I (ρ ∘ b) s →
      Wsk_value_d I ω c X B a i s x →
      Wt_eval_d I K ρ (St_realize_m I (.app t (m+1) (Fin.lastCases (.app d 0 Fin.elim0) fun j => .gen (b j)))) x := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  let u : N.Domain := ⟨B,weak.point⟩
  obtain_dep ⟨φ,fc,read⟩ := st_wsk_template_l z hw source tr weak.point form hi nm kr
  obtain_dep ⟨d,dval⟩ := st_value_app_l z hw source.1 weak (G := G) (φ := (.falsum : Formula 0 1)) True.intro
  obtain_dep ⟨t,tval⟩ := st_value_app_l z hw source.1 weak (G := G) fc
  refine ⟨d,t,?_⟩
  intro ρ b bX s x hx seq vx
  let p : Fin m → N.Domain := fun j => ⟨ρ (b j),bX j⟩
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  let y : N.Domain := ⟨x,hx⟩
  have vy := (read p seq y).mp vx
  have v₀ := dval ρ Fin.elim0 Fin.elim0 u (fun j => Fin.elim0 j) (Or.inr ⟨fun ⟨_,h⟩ => h.1,rfl⟩)
  refine tval ρ _ w y (fun j => ?_) vy
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [w,Fin.lastCases_last] using v₀
  · simp only [Fin.lastCases_castSucc,St_realize_m,Wt_eval_d]
    change (w j.castSucc).val = ρ (b j)
    exact congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := u) (cast := p) j)

/-- 若实际参数长度和公式根行是标准数，则同一值已有标准项代表。
    反编译读取原真值表；新项的显式种子仍全部来自 B 与 L。 -/
theorem bq_reverse_l {ω κ c X R B L V C S T D K C₀ T₀ P A F : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d I ω c X B C S T D K) (flat : Et_flat_d I ω c X B V C₀ T₀ P A F)
    (seeds : ∀ y, M.mem y V → M.mem y B ∨ M.mem y L) (sub : M.MemberSubset L κ)
    (standard : Omega_std_d ω) {t x : M.Domain} (tx : Rd_entry_d t x F) :
    ∃ s : Bq_term_m I ω B κ T L, Wt_eval_d I K bp_seed_l (St_realize_m I s.val) x := by
  classical
  let G := {y // M.mem y B} ⊕ {y // M.mem y κ}
  let seed : G → M.Domain := bp_seed_l
  obtain_dep ⟨ht,a,i,l,s,la,ts,vx⟩ := (flat.values t x).mp tx
  obtain_dep ⟨l',hl,s',hs,ts'⟩ := (flat.domain t).mp ht
  obtain_dep ⟨hl',hs'⟩ := (kp_pair_l (ZF.modelsKP z)).injective ts ts'
  subst l' s'
  obtain_dep ⟨a',ha,i',hi,la'⟩ := (flat.labels l).mp hl
  obtain_dep ⟨ha',hi'⟩ := (kp_pair_l (ZF.modelsKP z)).injective la la'
  subst a' i'
  obtain_dep ⟨n,hn,fs⟩ := (flat.params s).mp hs
  obtain_dep ⟨m,nm⟩ := standard n hn
  obtain_dep ⟨a₀,F₀,k,pr⟩ := (flat.codes a).mp ha
  obtain ⟨k₀,nk⟩ := standard k (hw.transitive (ZF.modelsKP z) a₀ pr.2.1.1 k pr.2.2)
  obtain_dep ⟨p,seq,hp⟩ := wt_seq_decode_l I (ZF.modelsKP z) nm fs
  obtain ⟨b,vb⟩ := wt_collect_l (fun j : Fin m => show ∃ b : G, seed b = p j ∧
      (∀ a, a ∈ (Wt_term_m.gen b : Wt_term_m G (St_label_m I ω T)).ord_support → M.mem a.val L) from by
    rcases seeds _ (hp j) with h | h
    · exact ⟨.inl ⟨p j,h⟩,rfl,by simp [Wt_term_m.ord_support]⟩
    · refine ⟨.inr ⟨p j,sub _ h⟩,rfl,?_⟩
      intro a ha
      have e : a = ⟨p j,sub _ h⟩ := List.mem_singleton.mp ha
      exact e.symm ▸ h)
  obtain_dep ⟨d,l',v⟩ := st_wsk_term_l z (G := G) hw source tr weak pr hi nm nk
  have eq : seed ∘ b = p := funext (fun j => (vb j).1)
  let args : Fin (m+1) → Wt_term_m G (St_label_m I ω T) := Fin.lastCases (.app d 0 Fin.elim0) (fun j => .gen (b j))
  refine ⟨⟨.app l' (m+1) args,?_⟩,v seed b (fun j => (vb j).1.symm ▸ flat.subset _ (hp j))
    (flat.graph.output_mem_of_pairMember tx) (eq.symm ▸ seq) vx⟩
  intro a ha
  obtain_dep ⟨l,hl,al⟩ := List.mem_flatten.mp (show a ∈ (List.ofFn fun i => (args i).ord_support).flatten from ha)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  have hj := al
  revert hj
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [args,Wt_term_m.ord_support]
  · simpa [args] using (vb j).2 a

end YesMetaZFC.SetTheory.Internal
end _merged_1_ReverseRealization
