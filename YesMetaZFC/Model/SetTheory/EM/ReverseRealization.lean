import YesMetaZFC.Model.SetTheory.EM.RealizationComparison
import YesMetaZFC.Model.SetTheory.EM.StandardDecode

/-! # 实际平坦项值的反向实现 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP z)

private theorem st_value_app_l {ω c X R u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (source : Smdl_d I c X R) (weak : Wsk_d I ω c X u C S T D K)
    {G : Type v} {n : Nat} {φ : Formula 0 (n+1)} (closed : φ.FreeClosed) :
    let N := smdl_structure_l I (R := R) source.2.1
    let d : N.Domain := ⟨u,weak.point⟩
    ∃ l : St_label_m I ω T, ∀ (seed : G → M.Domain) (t : Fin n → Wt_term_m G (St_label_m I ω T))
      (p : Fin n → N.Domain) (x : N.Domain),
      (∀ i, Wt_eval_d I K seed (St_realize_m I (t i)) (p i).val) →
      St_value_d φ (fun _ => d) p d x → Wt_eval_d I K seed (St_realize_m I (.app l n t)) x.val := by
  obtain ⟨⟨d,ψ,fc,l,raw⟩,arity,same⟩ := st_label_exists_l I z hw weak φ closed
  change d = n at arity
  subst d
  change HEq ψ φ at same
  cases same
  obtain ⟨a,i,li,code⟩ := raw
  refine ⟨⟨n,φ,fc,l,a,i,li,code⟩,?_⟩
  intro seed t p x values value
  obtain ⟨s,seq⟩ := wt_seq_exists_l I (ZF.modelsKP z) (fun j => (p j).val)
  obtain ⟨k,hk⟩ := num_exists_l (ZF.modelsKP z) n
  obtain ⟨q,lq⟩ := (kp_pair_l (ZF.modelsKP z)).total l.val s
  have hs := (weak.params s).mpr ⟨k,num_mem_l z.1 hw hk,seq.function_l I (ZF.modelsKP z) hk
    (fun j => (p j).property)⟩
  have hq := (weak.domain q).mpr ⟨l.val,l.property,s,hs,lq⟩
  have pad := st_pad_self_l (⟨u,weak.point⟩ : (smdl_structure_l I (R := R) source.2.1).Domain) p
  have vx := (code.value_l I z hw source ⟨u,weak.point⟩ x p (fun _ => ⟨u,weak.point⟩) seq).mpr
    (pad.symm ▸ value)
  exact ⟨fun j => (p j).val,s,q,values,seq,lq,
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
  obtain ⟨φ,fc,read⟩ := ssat_standard_l I z form.2.1 form.2.2 kr v vc
  obtain ⟨E,H,_,hE,hH,_,_,_,_⟩ := smdl_table_l I z source.1 form
  have decode := read source.1 (smem_ext_l I source.1 source.2 tr z.1) hE hH
  refine ⟨φ,fc,?_⟩
  intro p s seq
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  have fs := seq.function_l I kp nm (fun j => (p j).property)
  obtain ⟨f,hf,ff⟩ := senv_fill_exists_l I z (ω := ω) fs hB
  have pred (y : N.Domain) : Ssk_wit_d I ω c X B a i s y.val ↔ St_pred_d φ (fun _ => u) w y := by
    obtain ⟨g,hg,fg⟩ := senv_update_exists_l I z ff hi y.property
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
  obtain ⟨φ,fc,read⟩ := st_wsk_template_l z hw source tr weak.point form hi nm kr
  obtain ⟨d,dval⟩ := st_value_app_l z hw source.1 weak (G := G) (φ := (.falsum : Formula 0 1)) True.intro
  obtain ⟨t,tval⟩ := st_value_app_l z hw source.1 weak (G := G) fc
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
  obtain ⟨ht,a,i,l,s,la,ts,vx⟩ := (flat.values t x).mp tx
  obtain ⟨l',hl,s',hs,ts'⟩ := (flat.domain t).mp ht
  obtain ⟨hl',hs'⟩ := (kp_pair_l (ZF.modelsKP z)).injective ts ts'
  subst l' s'
  obtain ⟨a',ha,i',hi,la'⟩ := (flat.labels l).mp hl
  obtain ⟨ha',hi'⟩ := (kp_pair_l (ZF.modelsKP z)).injective la la'
  subst a' i'
  obtain ⟨n,hn,fs⟩ := (flat.params s).mp hs
  obtain ⟨m,nm⟩ := standard n hn
  obtain ⟨a₀,F₀,k,pr⟩ := (flat.codes a).mp ha
  obtain ⟨k₀,nk⟩ := standard k (hw.transitive (ZF.modelsKP z) a₀ pr.2.1.1 k pr.2.2)
  obtain ⟨p,seq,hp⟩ := wt_seq_decode_l I (ZF.modelsKP z) nm fs
  obtain ⟨b,vb⟩ := wt_collect_l (fun j : Fin m => show ∃ b : G, seed b = p j ∧
      (∀ a, a ∈ (Wt_term_m.gen b : Wt_term_m G (St_label_m I ω T)).ord_support → M.mem a.val L) from by
    rcases seeds _ (hp j) with h | h
    · exact ⟨.inl ⟨p j,h⟩,rfl,by simp [Wt_term_m.ord_support]⟩
    · refine ⟨.inr ⟨p j,sub _ h⟩,rfl,?_⟩
      intro a ha
      have e : a = ⟨p j,sub _ h⟩ := List.mem_singleton.mp ha
      exact e.symm ▸ h)
  obtain ⟨d,l',v⟩ := st_wsk_term_l z (G := G) hw source tr weak pr hi nm nk
  have eq : seed ∘ b = p := funext (fun j => (vb j).1)
  let args : Fin (m+1) → Wt_term_m G (St_label_m I ω T) := Fin.lastCases (.app d 0 Fin.elim0) (fun j => .gen (b j))
  refine ⟨⟨.app l' (m+1) args,?_⟩,v seed b (fun j => (vb j).1.symm ▸ flat.subset _ (hp j))
    (flat.graph.output_mem_of_pairMember tx) (eq.symm ▸ seq) vx⟩
  intro a ha
  obtain ⟨l,hl,al⟩ := List.mem_flatten.mp (show a ∈ (List.ofFn fun i => (args i).ord_support).flatten from ha)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  have hj := al
  revert hj
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [args,Wt_term_m.ord_support]
  · simpa [args] using (vb j).2 a

end YesMetaZFC.SetTheory.Internal
