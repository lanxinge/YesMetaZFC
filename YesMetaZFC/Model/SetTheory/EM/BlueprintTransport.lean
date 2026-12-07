import YesMetaZFC.Model.SetTheory.EM.ReverseRealization
import YesMetaZFC.Model.SetTheory.EM.ClubComparison

/-! # 从源模型到同一传递层的实际蓝图运输 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative Ideal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 对任意实际公式码，标准根的反编译只依赖程序。两边取相同的公式，
    再用原初等性比较由实际有限赋值补全的真值。 -/
theorem ssat_fill_elementary_l {ω c C R d X S a n F r k p q f g u v : M.Domain}
    (hC : Smem_d I c C R) (hX : Smem_d I d X S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    {V : M.Domain → M.Domain → Prop}
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, V (ρ.bound i).val (τ.bound i).val) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (hA : Sformula_d I ω a n F r) {l j : Nat} (nr : Num_d l r) (nk : Num_d j k)
    (pfn : M.IsSetFunctionFromTo I p k C) (qfn : M.IsSetFunctionFromTo I q k X)
    (fill : Senv_fill_d I ω u k p f) (fill' : Senv_fill_d I ω v k q g)
    (hu : M.mem u C) (hv : M.mem v X) (uv : V u v)
    (param : ∀ i x y, Rd_entry_d i x p → Rd_entry_d i y q → V x y) :
    Satisfies_d I ω c a f ↔ Satisfies_d I ω d a g := by
  classical
  let kp := ZF.modelsKP z
  obtain_dep ⟨xs,xsGraph,xC⟩ := wt_seq_decode_l I kp nk pfn
  obtain_dep ⟨ys,ysGraph,yX⟩ := wt_seq_decode_l I kp nk qfn
  obtain_dep ⟨E,H,_,hE,hH,_,_,_,_⟩ := smdl_table_l I z hC.1 hA
  obtain_dep ⟨E',H',_,hE',hH',_,_,_,_⟩ := smdl_table_l I z hX.1 hA
  let w (i : M.Domain) : Term (j+1) := if h : M.mem i k then
    .bound (Classical.choose ((wt_num_members_l z.1 nk i).mp h)).castSucc else .bound (Fin.last j)
  have wc i : (w i).freeSupport = [] := by by_cases h : M.mem i k <;> simp [w,h]
  obtain_dep ⟨φ,hφ,decode⟩ := ssat_standard_l I z hA.2.1 hA.2.2 nr w wc
  have read {Y R : M.Domain} {hY : ∃ x, M.mem x Y} {u p f : M.Domain}
      (hu : M.mem u Y) (hs : Senv_fill_d I ω u k p f)
      {a : Fin j → M.Domain} (seq : Wt_seq_d I a p) (inY : ∀ i, M.mem (a i) Y) :
      let N := smdl_structure_l I (R := R) hY
      let ρ : Env N (j+1) := St_env_m (fun _ => ⟨u,hu⟩) (fun i => ⟨a i,inY i⟩) ⟨u,hu⟩
      ∀ i, M.mem i ω → Rd_entry_d i ((w i).eval ρ).val f := by
    let N := smdl_structure_l I (R := R) hY
    let b : N.Domain := ⟨u,hu⟩
    let A : Fin j → N.Domain := fun i => ⟨a i,inY i⟩
    let ρ : Env N (j+1) := St_env_m (fun _ => b) A b
    change ∀ i, M.mem i ω → Rd_entry_d i ((w i).eval ρ).val f
    intro i hi
    by_cases hib : M.mem i k
    · let l := Classical.choose ((wt_num_members_l z.1 nk i).mp hib)
      have e : (w i).eval ρ = A l := by
        simp only [w,dite_eq_left hib]
        exact Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := b) (cast := A) l
      exact (hs.2 i _).mpr ⟨hi,Or.inl ⟨hib,(seq.entries i _).mpr
        ⟨l,Classical.choose_spec ((wt_num_members_l z.1 nk i).mp hib),(congrArg Subtype.val e).symm⟩⟩⟩
    · have e : (w i).eval ρ = b := by
        simp only [w,dite_eq_right hib]
        exact Fin.lastCases_last (motive := fun _ => N.Domain) (last := b) (cast := A)
      exact (hs.2 i _).mpr ⟨hi,Or.inr ⟨hib,congrArg Subtype.val e⟩⟩
  let σ : Env (rt_model_l C nc) (j+1) := St_env_m (fun _ => ⟨u,hu⟩) (fun i => ⟨xs i,xC i⟩) ⟨u,hu⟩
  let τ : Env (rt_model_l X nx) (j+1) := St_env_m (fun _ => ⟨v,hv⟩) (fun i => ⟨ys i,yX i⟩) ⟨v,hv⟩
  have same i : V (σ.bound i).val (τ.bound i).val := by
    refine Fin.lastCases ?_ (fun l => ?_) i
    · have σl : σ.bound (Fin.last j) = ⟨u,hu⟩ := Fin.lastCases_last (motive := fun _ => (rt_model_l C nc).Domain) ..
      have τl : τ.bound (Fin.last j) = ⟨v,hv⟩ := Fin.lastCases_last (motive := fun _ => (rt_model_l X nx).Domain) ..
      rw [σl,τl]
      exact uv
    · obtain_dep ⟨i,ni⟩ := num_exists_l kp l.val
      have hx := (xsGraph.entries i (xs l)).mpr ⟨l,ni,rfl⟩
      have hy := (ysGraph.entries i (ys l)).mpr ⟨l,ni,rfl⟩
      have σl : σ.bound l.castSucc = ⟨xs l,xC l⟩ := Fin.lastCases_castSucc (motive := fun _ => (rt_model_l C nc).Domain) ..
      have τl : τ.bound l.castSucc = ⟨ys l,yX l⟩ := Fin.lastCases_castSucc (motive := fun _ => (rt_model_l X nx).Domain) ..
      rw [σl,τl]
      exact param i _ _ hx hy
  let ψ := pure_raise_m φ
  let σ₀ : Env (smdl_structure_l I (R := R) hC.1.2.1) (j+1) := ⟨σ.bound,σ.free⟩
  let τ₀ : Env (smdl_structure_l I (R := S) hX.1.2.1) (j+1) := ⟨τ.bound,τ.free⟩
  have ev := elem ψ (pure_raise_closed_l _ hφ) σ τ same
  refine (satisfies_decode_l I z.1 hC.1 hA hE).trans (Iff.trans ?_ (ev.trans ?_))
  · exact (decode hC.1 (smem_ext_l I hC.1 hC.2 trC z.1) hE hH σ₀ f
      ((hE f).mpr (fill.function_l I pfn hu)) (read hu fill xsGraph xC)).trans
      ((pure_raise_sat_l φ σ₀).symm.trans ((smem_formula_l I hC nc ψ σ).symm))
  · exact (smem_formula_l I hX nx ψ τ).trans ((pure_raise_sat_l φ τ₀).trans
      ((decode hX.1 (smem_ext_l I hX.1 hX.2 trX z.1) hE' hH' τ₀ g
        ((hE' g).mpr (fill'.function_l I qfn hv)) (read hv fill' ysGraph yX)).symm.trans
        (satisfies_decode_l I z.1 hX.1 hA hE').symm))

/-- 同一段实参数取固定值，序数前段沿实际嵌入搬运。保留拼接与补全后的全部公式真值。 -/
theorem mc_truth_elementary_l {ω c C R d X S k B u n m p s t : M.Domain}
    (hC : Smem_d I c C R) (hX : Smem_d I d X S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (K : M.IsSetInjectionFromTo I k C X)
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (hu : Rd_entry_d u u k) (fix : ∀ x, M.mem x B → Rd_entry_d x x k)
    (hn : M.mem n ω) (hm : M.mem m ω) (hp : M.IsSetFunctionFromTo I p m B)
    (hs : M.IsSetFunctionFromTo I s n C) (ht : M.IsSetFunctionFromTo I t n X)
    (st : ∀ i x y, Rd_entry_d i x s → Rd_entry_d i y t → Rd_entry_d x y k)
    {a l F r : M.Domain} (hA : Sformula_d I ω a l F r) :
    Mc_truth_d I ω c C B u n a p s ↔ Mc_truth_d I ω d X B u n a p t := by
  let kp := ZF.modelsKP z
  have uC := K.1.input_mem_of_pairMember hu
  have uX := K.1.output_mem_of_pairMember hu
  have pC := hp.mono_target_l I (fun x hx => K.1.input_mem_of_pairMember (fix x hx))
  obtain_dep ⟨l',q,hl,add,qf,pre,tail⟩ := ZF.fseq_join_l I z hw hn hm hs pC
  obtain_dep ⟨q',q'f,comp⟩ := ZF.exists_compositionFunction z I qf K.1
  have qmap i x y (ix : Rd_entry_d i x q) (iy : Rd_entry_d i y q') : Rd_entry_d x y k := by
    obtain_dep ⟨_,x',ix',xy⟩ := (comp i y).mp iy
    exact qf.1.2 i x' x ix' ix ▸ xy
  have pre' : M.IsRestrictionOf I t q' n := by
    refine ⟨ht.1.1,fun i y => ⟨?_,?_⟩⟩
    · intro iy
      have hi := ht.input_mem_of_pairMember iy
      obtain_dep ⟨x,_,ix⟩ := hs.2.2 i hi
      have xq := ((pre.2 i x).mp ix).2
      exact ⟨hi,(comp i y).mpr ⟨qf.input_mem_of_pairMember xq,x,xq,st i x y ix iy⟩⟩
    · intro h
      obtain_dep ⟨x,_,ix⟩ := hs.2.2 i h.1
      obtain_dep ⟨y',_,iy'⟩ := ht.2.2 i h.1
      exact K.1.1.2 x y' y (st i x y' ix iy') (qmap i x y ((pre.2 i x).mp ix).2 h.2) ▸ iy'
  have tail' : Fs_tail_d I n m q' p := by
    refine ⟨hp.1.1,fun j x => ⟨?_,?_⟩⟩
    · intro jx
      obtain_dep ⟨hj,i,hi,ix⟩ := (tail.2 j x).mp jx
      exact ⟨hj,i,hi,(comp i x).mpr ⟨qf.input_mem_of_pairMember ix,x,ix,fix x (hp.output_mem_of_pairMember jx)⟩⟩
    · rintro ⟨hj,i,ha,ix⟩
      obtain_dep ⟨y,_,jy⟩ := hp.2.2 j hj
      obtain_dep ⟨_,i',ha',iy⟩ := (tail.2 j y).mp jy
      obtain_dep ⟨_,_,unique⟩ := ZF.ordinalAddition_existsUnique z I n ((hw.members_areOrdinals kp m hm).mem hj)
      have ie := (unique i' ha').trans (unique i ha).symm
      have yx := K.1.1.2 y y x (fix y (hp.output_mem_of_pairMember jy)) (qmap i y x (ie ▸ iy) ix)
      exact yx ▸ jy
  obtain_dep ⟨f,ff,_⟩ := senv_fill_exists_l I z (ω := ω) qf uC
  obtain_dep ⟨f',ff',_⟩ := senv_fill_exists_l I z (ω := ω) q'f uX
  obtain_dep ⟨j,nj⟩ := standard l' hl
  obtain_dep ⟨i,ni⟩ := standard r (hw.transitive kp l hA.2.1.1 r hA.2.2)
  exact (mc_truth_decode_l I z hw hm hp hl add qf pre tail ff).trans
    ((ssat_fill_elementary_l z hC hX trC trX elem hA ni nj qf q'f ff ff' uC uX hu qmap).trans
      (mc_truth_decode_l I z hw hm hp hl add q'f pre' tail' ff').symm)

/-- 收缩到实际传递层后，原蓝图集合逐码读取坍塌后的不可分辨元。
    此处保持全部内部公式码、原参数图及原蓝图集合。 -/
theorem bp_elementary_rebase_l
    {ω κ δ c C R d X S k B u H D K e J F A P T Q C₀ S₀ : M.Domain}
    (hC : Smem_d I c C R) (hX : Smem_d I d X S) (trC : M.TransitiveSet C) (trX : M.TransitiveSet X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (kf : M.IsSetInjectionFromTo I k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (hu : Rd_entry_d u u k) (fix : ∀ x, M.mem x B → Rd_entry_d x x k)
    (hκ : M.IsOrdinal κ) (hH : M.MemberSubset H κ)
    (hD : Bp_set_d I ω d X B u H J D) (ind : Mc_indiscernible_d I ω d X B u H)
    (family : Mc_family_d (ZF.modelsKP z) ω κ d X B u C₀ Q S₀ P T J A F)
    (he : M.IsSetFunctionFromTo I e δ K) (inc : M.IsIncreasingOrdinalSequence I e δ)
    (ωδ : M.MemberSubset ω δ) (cover : ∀ x, M.mem x K → ∃ y, M.mem y H ∧ Rd_entry_d x y k) :
    Bp_set_d I ω c C B u K J D ∧ Mc_indiscernible_d I ω c C B u K := by
  let kp := ZF.modelsKP z
  have lift {n s} (hs : Fn0_d n K s) (si : M.IsIncreasingOrdinalSequence I s n) :
      ∃ t, Fn0_d n H t ∧ M.IsIncreasingOrdinalSequence I t n ∧
        ∀ {a l F r m p}, Sformula_d I ω a l F r → M.mem n ω → M.mem m ω → Fn0_d m B p →
          (Mc_truth_d I ω c C B u n a p s ↔ Mc_truth_d I ω d X B u n a p t) := by
    have rt (x : M.Domain) (hx : M.mem x K) : M.mem x C := by
      obtain_dep ⟨y,_,xy⟩ := cover x hx
      exact kf.1.input_mem_of_pairMember xy
    have sf := fn0_function_l kp (hs.retarget_l fun _ x hx => rt x (hs.bound_l hx).2)
    obtain_dep ⟨t,tf,ts⟩ := ZF.exists_compositionFunction z I sf kf.1
    have map i x y (ix : Rd_entry_d i x s) (iy : Rd_entry_d i y t) : Rd_entry_d x y k := by
      obtain_dep ⟨_,x',ix',xy⟩ := (ts i y).mp iy
      exact sf.1.2 i x' x ix' ix ▸ xy
    have ht : M.IsSetFunctionFromTo I t n H := ⟨tf.1,tf.2.1,fun i hi => (tf.2.2 i hi).imp fun y hy => by
      obtain_dep ⟨_,x,ix,xy⟩ := (ts i y).mp hy.2
      obtain_dep ⟨v,hv,xv⟩ := cover x (hs.bound_l ix).2
      exact ⟨kf.1.1.2 x v y xv xy ▸ hv,hy.2⟩⟩
    have ti : M.IsIncreasingOrdinalSequence I t n := by
      refine ⟨⟨⟨si.1.1.1,ht.1,ht.2.1⟩,fun i _ y iy => hκ.mem (hH y (ht.output_mem_of_pairMember iy))⟩,?_⟩
      intro i hi j hj ij x y ix jy
      obtain_dep ⟨a,_,ia⟩ := sf.2.2 i hi
      obtain_dep ⟨b,_,jb⟩ := sf.2.2 j hj
      exact (km a b x y (map i a x ia ix) (map j b y jb jy)).mp (si.2 i hi j hj ij a b ia jb)
    exact ⟨t,fn0_of_function_l kp ht,ti,fun ha hn hm hp => mc_truth_elementary_l z hC hX trC trX elem kf
      hw standard hu fix hn hm (fn0_function_l kp hp) sf tf map ha⟩
  have indK : Mc_indiscernible_d I ω c C B u K := by
    intro a l F r n m p s t ha hn hm hp hs ht si ti
    obtain_dep ⟨s',hs',si',sr⟩ := lift hs si
    obtain_dep ⟨t',ht',ti',tr⟩ := lift ht ti
    exact (sr ha hn hm hp).trans ((ind a l F r n m p s' t' ha hn hm hp hs' ht' si' ti').trans (tr ha hn hm hp).symm)
  refine ⟨fun j => ?_,indK⟩
  constructor
  · intro hj
    obtain_dep ⟨hJ,a,n,p,task,htruth⟩ := (hD j).mp hj
    obtain_dep ⟨v,hv,p',hp',pair⟩ := (family.domain j).mp hJ
    obtain_dep ⟨a',ha',n',hn',av⟩ := (family.labels v).mp hv
    obtain ⟨rfl,rfl,rfl⟩ := task.unique_l I (show Mc_task_d I j a' n' p' from ⟨v,av,pair⟩)
    obtain_dep ⟨l,F,r,ha⟩ := (family.codes a).mp ha'
    obtain_dep ⟨m,hm,pfn⟩ := (family.params p).mp hp'
    refine_pack ⟨hJ,a,n,p,task,fun s hs si => ?_⟩
    obtain_dep ⟨t,ht,ti,tr⟩ := lift hs si
    exact (tr ha hn' hm (fn0_of_function_l kp pfn)).mpr (htruth t ht ti)
  · rintro ⟨hJ,a,n,p,task,htruth⟩
    obtain_dep ⟨v,hv,p',hp',pair⟩ := (family.domain j).mp hJ
    obtain_dep ⟨a',ha',n',hn',av⟩ := (family.labels v).mp hv
    obtain ⟨rfl,rfl,rfl⟩ := task.unique_l I (show Mc_task_d I j a' n' p' from ⟨v,av,pair⟩)
    obtain_dep ⟨l,F,r,ha⟩ := (family.codes a).mp ha'
    obtain_dep ⟨m,hm,pfn⟩ := (family.params p).mp hp'
    obtain_dep ⟨L,s,_,sub,_,sf,si⟩ := bp_initial_exists_l I z (hw.members_areOrdinals kp n hn')
      (fun i hi => ωδ i (hw.transitive kp n hn' i hi)) he inc
    have hs : Fn0_d n K s := (fn0_of_function_l kp sf.1.1).mono_target_l sub
    obtain_dep ⟨t,ht,ti,tr⟩ := lift hs si
    have hp := fn0_of_function_l kp pfn
    exact (hD.read_l I ind hJ task ha hn' hm hp ht ti).mpr ((tr ha hn' hm hp).mp (htruth s hs si))

/-- 两边的实际坍塌层分别由各自的项商产生。在同一个种子与同一高度下，
    层与任务池的唯一性允许使用两个实际 club 逐码比较原蓝图。 -/
theorem bp_relative_club_eq_l {ω δ S B Y₀ Y₁ c₀ c₁ R₀ R₁ H₀ H₁ D₀ D₁ J₀ J₁ U₀ U₁ C₀ C₁ T₀ T₁ : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (lev₀ : Ja_value_d S δ Y₀) (lev₁ : Ja_value_d S δ Y₁)
    (src₀ : Smem_d I c₀ Y₀ R₀) (src₁ : Smem_d I c₁ Y₁ R₁)
    (code₀ : Scode_d I ω C₀) (code₁ : Scode_d I ω C₁)
    (param₀ : Fseq_space_d I ω B U₀) (param₁ : Fseq_space_d I ω B U₁)
    (label₀ : M.IsCartesianProduct I T₀ C₀ ω) (label₁ : M.IsCartesianProduct I T₁ C₁ ω)
    (task₀ : M.IsCartesianProduct I J₀ T₀ U₀) (task₁ : M.IsCartesianProduct I J₁ T₁ U₁)
    (club₀ : Oc_club_d δ H₀) (club₁ : Oc_club_d δ H₁)
    (bp₀ : Bp_set_d I ω c₀ Y₀ B B H₀ J₀ D₀) (bp₁ : Bp_set_d I ω c₁ Y₁ B B H₁ J₁ D₁)
    (ind₀ : Mc_indiscernible_d I ω c₀ Y₀ B B H₀) (ind₁ : Mc_indiscernible_d I ω c₁ Y₁ B B H₁) : D₀ = D₁ := by
  have eq := ja_value_unique_l S (ZF.models_kpi_l z) lev₀ lev₁
  subst Y₁
  obtain_dep ⟨ce,re⟩ := smem_unique_l I z.1 src₀ src₁
  subst c₁ R₁
  have he := scode_unique_l I z.1 code₀ code₁
  subst C₁
  have pe := z.1.eq_of_same_members U₀ U₁ (fun p => (param₀ p).trans (param₁ p).symm)
  subst U₁
  have te := z.1.eq_of_same_members T₀ T₁ (fun p => (label₀ p).trans (label₁ p).symm)
  subst T₁
  have je := z.1.eq_of_same_members J₀ J₁ (fun p => (task₀ p).trans (task₁ p).symm)
  subst J₁
  obtain_dep ⟨C,Q,S',P,T,J,A,F,family⟩ := mc_family_exists_l z hw δ c₀ Y₀ B B
  have he := scode_unique_l I z.1 code₀ family.codes
  subst C
  have pe := z.1.eq_of_same_members U₀ Q (fun p => (param₀ p).trans (family.params p).symm)
  subst Q
  have te := z.1.eq_of_same_members T₀ T (fun p => (label₀ p).trans (family.labels p).symm)
  subst T
  have je := z.1.eq_of_same_members J₀ J (fun p => (task₀ p).trans (family.domain p).symm)
  subst J
  exact bp_common_club_eq_l z hw above reg family club₀ club₁ bp₀ bp₁ ind₀ ind₁

end YesMetaZFC.SetTheory.Internal
