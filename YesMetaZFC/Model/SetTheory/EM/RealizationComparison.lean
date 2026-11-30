import YesMetaZFC.Model.SetTheory.EM.RelativeWitness
import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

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
  obtain ⟨b,r,_,cover,_,t,_,et,_⟩ := wt_common_parameters_l z.1 ord s.val s.val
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
  obtain ⟨f,i,code⟩ := st_code_exists_l I z hw φ fc
  obtain ⟨p₀,fp⟩ := wt_seq_exists_l I kp (fun j => (ps j).val)
  obtain ⟨k,nk⟩ := num_exists_l kp m
  have fs := fp.function_l I kp nk (fun j => (pv j).elim (bv _) (lv _))
  have hP := (flat.params p₀).mpr ⟨k,num_mem_l z.1 hw nk,fs⟩
  have iω : M.mem i ω := by
    obtain ⟨_,_,_,_,_,_,iN,_⟩ := code
    exact num_mem_l z.1 hw iN
  have fC : M.mem f C₀ := (flat.codes f).mpr (by
    obtain ⟨l,G,k,_,hf,_,_,_⟩ := code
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
  obtain ⟨l,fl⟩ := I.total f i
  obtain ⟨t₀,lt⟩ := I.total l p₀
  have ht := (flat.domain t₀).mpr ⟨l,(flat.labels l).mpr ⟨f,fC,i,iω,fl⟩,p₀,hP,lt⟩
  refine ⟨t₀,(flat.values t₀ x).mpr ⟨ht,f,i,l,p₀,fl,lt,Or.inl val⟩,l,p₀,lt,?_⟩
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
