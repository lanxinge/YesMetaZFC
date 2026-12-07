import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms
import YesMetaZFC.Model.SetTheory.Images.RealSequenceImage
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequenceMap

/-! # sharp 的单实参数编译 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive Model.Forcing.Internal
universe u v

/-- 原序数槽保持原次序，实参数从解码列读取，实数基集仍为末槽。 -/
private noncomputable def bp_unpack_l {A : Type v} {n m : Nat} (e : Fin (n+2) → A) (w : Fin (3+m) → A) :
    Fin (n+m+1) → A :=
  Fin.lastCases (e (Fin.last (n+1))) (Fin.addCases (fun i => e i.castSucc.castSucc) (fun j => w (j.natAdd 3)))

private noncomputable def bp_pack_body_m {n m : Nat} (φ : Formula 1 (n+m+1)) (d : Nat)
    (e : Fin (n+2) → Term d) (w : Fin (3+m) → Term d) : Formula 1 d :=
  let ω := w (Fin.castAdd m (0 : Fin 3))
  let l := w (Fin.castAdd m (1 : Fin 3))
  let p := w (Fin.castAdd m (2 : Fin 3))
  .conj (Formula.isOmega ω) (.conj (num_m m l)
    (.conj (Formula.isFunctionFromTo kpair_convention_l p l (e (Fin.last (n+1))))
      (.conj (rs_code_m ω p (e (Fin.last n).castSucc))
        (.conj (st_conj_m (fun i : Fin m => .existsE
          (.conj (num_m i.val .newest) (rd_entry0_m .newest (w (i.natAdd 3)).weaken p.weaken))))
          (φ.bind (bp_unpack_l e w))))))

private noncomputable def bp_pack_m {n m : Nat} (φ : Formula 1 (n+m+1)) : Formula 1 (n+2) :=
  st_bind_m (3+m) (bp_pack_body_m φ)

private theorem bp_pack_closed_l {n m : Nat} (φ : Formula 1 (n+m+1)) (cl : φ.FreeClosed) :
    (bp_pack_m φ).FreeClosed := by
  apply st_bind_closed_l (bp_pack_body_m φ)
  intro d e w he hw
  refine_pack ⟨Formula.isOmega_freeClosed _ (hw _),num_closed_l _ _ (hw _),
    Formula.isFunctionFromTo_freeClosed _ _ _ _ (hw _) (hw _) (he _),
    rs_code_m_freeClosed _ _ _ (hw _) (hw _) (he _),st_conj_closed_l _ (fun i =>
      ⟨num_closed_l _ _ rfl,rd_entry0_m_freeClosed _ _ _ rfl
        ((Definitional.Term.freeSupport_weaken _).trans (hw _))
        ((Definitional.Term.freeSupport_weaken _).trans (hw _))⟩),?_⟩
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ φ).mpr cl
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [bp_unpack_l,Fin.lastCases_last] using he (Fin.last (n+1))
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [bp_unpack_l,Fin.lastCases_castSucc,Fin.addCases_left] using he j.castSucc.castSucc
    · simpa only [bp_unpack_l,Fin.lastCases_castSucc,Fin.addCases_right] using hw (j.natAdd 3)

private theorem bp_pack_sat_l {N : Structure.{u}} (z : N.Models ZF)
    {n m : Nat} (φ : Formula 1 (n+m+1)) (cl : φ.FreeClosed) (ρ : Env N (n+2))
    {ω B b p l : N.Domain} (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B)
    (bρ : ρ.bound (Fin.last n).castSucc = b) (Bρ : ρ.bound (Fin.last (n+1)) = B)
    (r : Fin m → N.Domain) (hr : ∀ i, N.mem (r i) B) (hl : Num_d m l)
    (hp : Wt_seq_d (kp_pair_l (ZF.modelsKP z)) r p) (code : Rs_code_d (kp_pair_l (ZF.modelsKP z)) ω p b) :
    Formula.satisfies ρ (bp_pack_m φ) ↔ Formula.satisfies
      (⟨Fin.lastCases B (Fin.addCases (fun i => ρ.bound i.castSucc.castSucc) r),fun _ => B⟩ : Env N (n+m+1)) φ := by
  let I := kp_pair_l (ZF.modelsKP z)
  let c (i : Fin 3) := Fin.castAdd m i
  let args := (⟨Fin.lastCases B (Fin.addCases (fun i => ρ.bound i.castSucc.castSucc) r),fun _ => B⟩ : Env N (n+m+1))
  let P (w : Fin (3+m) → N.Domain) := N.IsOmega (w (c 0)) ∧ Num_d m (w (c 1)) ∧
    N.IsSetFunctionFromTo I (w (c 2)) (w (c 1)) B ∧ Rs_code_d I (w (c 0)) (w (c 2)) b ∧
    (∀ j : Fin m, ∃ i, Num_d j.val i ∧ Rd_entry_d i (w (j.natAdd 3)) (w (c 2))) ∧
    Formula.satisfies (⟨bp_unpack_l ρ.bound w,fun _ => B⟩ : Env N (n+m+1)) φ
  have read := st_bind_sat_l ρ (bp_pack_body_m φ) P (by
    intro d η e w he _
    let v i := (w i).eval η
    have val i : ((bp_unpack_l e w i).eval η) = bp_unpack_l ρ.bound v i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [bp_unpack_l,Fin.lastCases_last] using he (Fin.last (n+1))
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [bp_unpack_l,Fin.lastCases_castSucc,Fin.addCases_left] using he j.castSucc.castSucc
        · simp only [bp_unpack_l,Fin.lastCases_castSucc,Fin.addCases_right,v]
    have sat := (Formula.satisfies_bind η (bp_unpack_l e w) φ).trans
      (Formula.closed_env_l φ cl (funext val) : Formula.satisfies _ φ ↔
        Formula.satisfies (⟨bp_unpack_l ρ.bound v,fun _ => B⟩ : Env N (n+m+1)) φ)
    let row (i : Fin m) : Formula 1 d := .existsE
      (.conj (num_m i.val .newest) (rd_entry0_m .newest (w (i.natAdd 3)).weaken (w (c 2)).weaken))
    have conj : Formula.satisfies η (st_conj_m row) ↔
        ∀ j : Fin m, ∃ i, Num_d j.val i ∧ Rd_entry_d i (v (j.natAdd 3)) (v (c 2)) := by
      refine (st_conj_sat_l η row).trans (forall_congr' fun j => ?_)
      change Formula.satisfies η (row j) ↔ _
      simp only [row,v,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,num_sat_l,
        rd_entry0_sat_l z.1,Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
    change Formula.satisfies η (bp_pack_body_m φ d e w) ↔ P v
    simp only [bp_pack_body_m,P,c,Formula.satisfies_conj_iff,Formula.satisfies_isOmega_iff,num_sat_l,
      Formula.satisfies_isFunctionFromTo_iff I z.1,rs_code_sat_l I z.1,he,Bρ,bρ,sat]
    change (_ ∧ _ ∧ _ ∧ _ ∧ Formula.satisfies η (st_conj_m row) ∧ _) ↔ _
    rw [conj])
  have fixed {w : Fin (3+m) → N.Domain} (eq : ∀ i : Fin m, w (i.natAdd 3) = r i) :
      bp_unpack_l ρ.bound w = args.bound := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [bp_unpack_l,args,Fin.lastCases_last] using Bρ
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [bp_unpack_l,args,Fin.lastCases_castSucc,Fin.addCases_left]
      · simpa only [bp_unpack_l,args,Fin.lastCases_castSucc,Fin.addCases_right] using eq j
  have fn := hp.function_l I (ZF.modelsKP z) hl hr
  change Formula.satisfies ρ (st_bind_m (3+m) (bp_pack_body_m φ)) ↔ Formula.satisfies args φ
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨w,hw,_,fw,bc,rows,h⟩
    have eqω := z.1.eq_of_same_members (w (c 0)) ω fun x => ⟨hw.2 ω space.1.1 x,space.1.2 _ hw.1 x⟩
    have eqp := rs_code_unique_l z space fw fn (eqω ▸ bc) code
    apply (Formula.closed_env_l φ cl (fixed ?_)).mp h
    intro j
    obtain_dep ⟨i,hi,edge⟩ := rows j
    exact fn.1.2 i _ _ (eqp ▸ edge) ((hp.entries i (r j)).mpr ⟨j,hi,rfl⟩)
  · intro h
    let w : Fin (3+m) → N.Domain := Fin.addCases (Fin.cases ω (Fin.cases l (fun _ => p))) r
    have eq j : w (j.natAdd 3) = r j := Fin.addCases_right j
    refine_pack ⟨w,?_,?_,?_,?_,?_,(Formula.closed_env_l φ cl (fixed eq)).mpr h⟩
    · simp only [w,c,Fin.addCases_left]
      exact space.1
    · simp only [w,c,Fin.addCases_left]
      exact hl
    · simp only [w,c,Fin.addCases_left]
      exact fn
    · simp only [w,c,Fin.addCases_left]
      exact code
    · intro j
      obtain_dep ⟨i,hi⟩ := num_exists_l (ZF.modelsKP z) j.val
      refine ⟨i,hi,?_⟩
      simp only [w,c,Fin.addCases_left,Fin.addCases_right]
      exact (hp.entries i (r j)).mpr ⟨j,hi,rfl⟩

private theorem bp_seq_image_l {L : Structure.{u}} {M : Structure.{v}} (zL : L.Models ZF) (z : M.Models ZF)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, L.mem x a ∧ e x = y)
    {n : Nat} {r : Fin n → L.Domain} {p : L.Domain} (hp : Wt_seq_d (kp_pair_l (ZF.modelsKP zL)) r p) :
    Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (e ∘ r) (e p) := by
  have number {i : Nat} {a : L.Domain} (ha : Num_d i a) : Num_d i (e a) := by
    let ρ : Env L 1 := ⟨fun _ => a,fun _ => a⟩
    exact (num0_sat_l z.1 i (image_env_l e ρ) .newest).mp
      ((delta0_image_l e ei ef (num0_delta_l i .newest) ρ).mp ((num0_sat_l zL.1 i ρ .newest).mpr ha))
  refine ⟨fun q hq => ?_,fun i a => ⟨?_,?_⟩⟩
  · obtain ⟨q₀,hq₀,rfl⟩ := (ef p q).mp hq
    obtain_dep ⟨i,a,pair⟩ := hp.pairs q₀ hq₀
    exact ⟨e i,e a,image_kpair_l e ef pair⟩
  · intro edge
    obtain_dep ⟨i,a,ia,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP zL) z.1 e ei ef edge
    obtain ⟨j,hj,rfl⟩ := (hp.entries i a).mp ia
    exact ⟨j,number hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i₀,hi₀⟩ := num_exists_l (ZF.modelsKP zL) j.val
    have eq := num_unique_l z.1 (number hi₀) hj
    exact eq ▸ (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP zL)) z.1 i₀ (r j) p).mp
      ((hp.entries i₀ (r j)).mpr ⟨j,hi₀,rfl⟩)

section
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 固定参数尾在集合模型中给出同长前缀连续的载荷函数，并读取编译所用的实际列。 -/
theorem bp_pack_map_l {ω B : M.Domain} (space : Baire_d I ω B) (r : List {x // M.mem x B}) :
    ∃ o t f, Rs_cons_map_d I ω B o t f ∧
      ∀ x (hx : M.mem x B) q b, Wt_seq_d I (fun i => ((⟨x,hx⟩ :: r).get i).val) q →
        Rs_pack_d I ω q b → Rd_entry_d x b f := by
  let kp := ZF.modelsKP z
  obtain_dep ⟨o,empty,_⟩ := space.1.1.1
  obtain_dep ⟨t,ht⟩ := wt_seq_exists_l I kp (fun i => (r.get i).val)
  obtain_dep ⟨n,hn⟩ := num_exists_l kp r.length
  obtain_dep ⟨f,map⟩ := rs_cons_map_l z space empty (num_mem_l z.1 space.1 hn)
    (ht.function_l I kp hn (fun i => (r.get i).property))
  refine ⟨o,t,f,map,fun x hx q b hq pack => (map.read x b).mpr ⟨hx,q,?_,pack⟩⟩
  refine ⟨hq.pairs,fun i y => ⟨?_,?_⟩⟩
  · intro iy
    obtain ⟨j,hj,rfl⟩ := (hq.entries i y).mp iy
    revert hj
    refine Fin.cases ?_ (fun k => ?_) j
    · intro hi
      exact .inl ⟨num_unique_l z.1 hi empty,rfl⟩
    · rintro ⟨k₀,hk₀,step⟩
      exact .inr ⟨k₀,(ht.entries _ _).mpr ⟨k,hk₀,by simp only [List.get_cons_succ']⟩,step⟩
  · rintro (⟨rfl,rfl⟩ | ⟨k,ky,step⟩)
    · exact (hq.entries _ _).mpr ⟨0,empty,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := (ht.entries k y).mp ky
      exact (hq.entries _ _).mpr ⟨j.succ,⟨k,hj,step⟩,by simp only [List.get_cons_succ']⟩

/-- 原蓝图的任务只有一个实参数槽。规范载荷在源的传递模型中产生，
    沿包含映射保留其全部二值坐标，再用原蓝图读取同一编译码。 -/
theorem bp_packed_member_query_l {ω κ c X R B H J D Cw Sw T Dw K Cf Q S P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    {nx : Nonempty {x // M.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    {wX : M.mem ω X} {bX : M.mem B X}
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) ⟨ω,wX⟩ ⟨B,bX⟩)
    (ord : M.MemberSubset κ X) (reals : M.MemberSubset B X)
    (weak : Wsk_d I ω c X B Cw Sw T Dw K)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B B Cf Q S P Tf J A Ff)
    (bp : Bp_set_d I ω c X B B H J D) (ind : Mc_indiscernible_d I ω c X B B H)
    (t : Bp_term_m I ω B κ T) (ht : Bp_supported_d I H t)
    {y : M.Domain} (ty : Wt_eval_d I K bp_seed_l (St_realize_m I t) y) :
    ∃ (a n : M.Domain) (r : List {x // M.mem x B}), M.mem n ω ∧
      ∀ x (hx : M.mem x B), ∃ q b p j,
        Wt_seq_d I (fun i => ((⟨x,hx⟩ :: r).get i).val) q ∧ Rs_pack_d I ω q b ∧ M.mem b B ∧
        Wt_seq_d I (fun _ : Fin 1 => b) p ∧ Mc_task_d I j a n p ∧ M.mem j J ∧
        (M.mem j D ↔ M.PairMember I x y R) := by
  let kp := ZF.modelsKP z
  let L := rt_model_l X nx
  let U := kp_pair_l (ZF.modelsKP zX)
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : L.Domain) (v : M.Domain) : M.mem v (e a) ↔ ∃ u, L.mem u a ∧ e u = v :=
    ⟨fun h => ⟨⟨v,tr a.val a.property v h⟩,h,rfl⟩,fun ⟨u,h,hu⟩ => hu ▸ h⟩
  obtain_dep ⟨o,inc,cover⟩ := wt_ordinal_sort_l z.1 oκ t.ord_support
  let r := t.base_support
  obtain ⟨t₀,et⟩ := wt_parameters_reindex_l o r t (fun i hi => (cover i).mpr hi) (fun _ h => h)
  obtain ⟨t₁,lift⟩ := wt_parameters_cons_l o r t₀
  let s₁ : Wt_term_m (Fin (o.length + (r.length + 1))) (St_label_m I ω T) :=
    .gen (Fin.natAdd o.length (0 : Fin (r.length + 1)))
  let ψ := bp_template_m I true s₁ t₁
  let φ := pure_raise_m ψ
  have cl : φ.FreeClosed := pure_raise_closed_l ψ (bp_template_closed_l I true s₁ t₁)
  obtain_dep ⟨a,l,F,k,ha,compile⟩ := pr_source_compile_l I z (B := B) hw src.1 (bp_pack_m φ)
    (bp_pack_closed_l φ cl) reals bX
  obtain_dep ⟨n,g,hn,hg,_,incr⟩ := wt_support_sequence_l I kp hw oκ o inc
  let a₀ (i : Fin o.length) := (o.get i).val
  have aX i := ord (a₀ i) (o.get i).property
  have inH i := ht (o.get i) ((cover _).mp (List.get_mem o i))
  have fg := hg.function_l I kp hn inH
  obtain ⟨one,h₁⟩ := num_exists_l kp 1
  have nω := num_mem_l z.1 hw hn
  refine ⟨a,n,r,nω,fun x hx => ?_⟩
  let xq := ⟨x,hx⟩ :: r
  let v (i : Fin (r.length + 1)) : L.Domain := ⟨(xq.get i).val,reals _ (xq.get i).property⟩
  have vB i : L.mem (v i) ⟨B,bX⟩ := (xq.get i).property
  obtain_dep ⟨d,hd⟩ := num_exists_l (ZF.modelsKP zX) (r.length+1)
  obtain_dep ⟨q,hq⟩ := wt_seq_exists_l U (ZF.modelsKP zX) v
  have fq := hq.function_l U (ZF.modelsKP zX) hd vB
  obtain_dep ⟨b,hb,pack,code⟩ := rs_pack_exists_l zX space (num_mem_l zX.1 space.1 hd) fq
  obtain_dep ⟨p,hp⟩ := wt_seq_exists_l I kp (fun _ : Fin 1 => b.val)
  have fp := hp.function_l I kp h₁ (fun _ => hb)
  have oneω := num_mem_l z.1 hw h₁
  obtain_dep ⟨j,hj,task,_⟩ := family.index_l z ((family.codes a).mpr ⟨l,F,k,ha⟩)
    nω ((family.params p).mpr ⟨one,oneω,fp⟩)
  have read := bp.read_l I ind hj task ha nω oneω (fn0_of_function_l kp fp) (fn0_of_function_l kp fg) incr
  have native := compile a₀ (fun _ : Fin 1 => b.val) n p g hn hg hp aX (fun _ => hb)
  let ρ := pr_env_l I (R := R) src.1.2.1 a₀ (fun _ : Fin 1 => b.val) B aX (fun _ => b.property) bX
  let τ : Env L (o.length+2) := ⟨ρ.bound,ρ.free⟩
  have bτ : τ.bound (Fin.last o.length).castSucc = b := by
    apply Subtype.ext
    change Pr_values_l a₀ (fun _ : Fin 1 => b.val) B ((Fin.natAdd o.length (0 : Fin 1)).castSucc) = b.val
    simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right]
  have Bτ : τ.bound (Fin.last (o.length+1)) = (⟨B,bX⟩ : L.Domain) := by
    apply Subtype.ext
    change Pr_values_l a₀ (fun _ : Fin 1 => b.val) B (Fin.last (o.length+1)) = B
    exact Fin.lastCases_last
  have aτ (i : Fin o.length) : τ.bound i.castSucc.castSucc = (⟨a₀ i,aX i⟩ : L.Domain) := by
    apply Subtype.ext
    change Pr_values_l a₀ (fun _ : Fin 1 => b.val) B ((Fin.castAdd 1 i).castSucc) = a₀ i
    simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left]
  have decoded := bp_pack_sat_l zX φ cl τ space bτ Bτ v vB hd hq code
  let ρ₀ := pr_env_l I (R := R) (m := r.length+1) src.1.2.1 a₀ (fun i => (xq.get i).val) B aX
    (fun i => (v i).property) bX
  let τ₀ : Env L (o.length+(r.length+1)+1) := ⟨ρ₀.bound,ρ₀.free⟩
  have env : (Fin.lastCases (⟨B,bX⟩ : L.Domain) (Fin.addCases (fun i => τ.bound i.castSucc.castSucc) v)) = τ₀.bound := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine Fin.lastCases_last.trans (Subtype.ext ?_)
      simp only [τ₀,ρ₀,pr_env_l,Pr_values_l,Fin.lastCases_last]
    · refine (Fin.lastCases_castSucc j).trans ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine (Fin.addCases_left j).trans ((aτ j).trans (Subtype.ext ?_))
        simp only [τ₀,ρ₀,pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left]
      · refine (Fin.addCases_right j).trans (Subtype.ext ?_)
        simp only [τ₀,ρ₀,pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right,v]
  let s : Bp_term_m I ω B κ T := .gen (.inl ⟨x,hx⟩)
  have es : wt_parameters_expand_l o xq s₁ = s := by
    simp only [s,s₁,wt_parameters_expand_l,Wt_term_m.subst,wt_parameter_gen_l,Fin.addCases_right]
    rfl
  let ext := smem_ext_l I src.1 src.2 tr z.1
  have value := bp_template_value_l z hw src.1 ord reals bX weak ext true s t o xq s₁ t₁ es
    ((lift ⟨x,hx⟩).trans et) rfl ty
  refine_pack ⟨q.val,b.val,p,j,bp_seq_image_l zX z e ei ef hq,pack.image_l zX z e ei ef space fq,hb,hp,task,hj,?_⟩
  exact read.trans (native.trans ((smem_formula_l I src nx _ τ).symm.trans (decoded.trans
    ((Formula.closed_env_l φ cl env).trans ((smem_formula_l I src nx _ τ₀).trans
      ((pure_raise_sat_l ψ ρ₀).trans value))))))

end
end YesMetaZFC.SetTheory.Internal
