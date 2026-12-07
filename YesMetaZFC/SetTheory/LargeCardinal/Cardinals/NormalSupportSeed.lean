import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportComponent

/-! # 有限支撑项的正规种子与常值 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_point_term_d / nm_point_term_m (a t) in M :=
  ⟪(∃ f s i, kpair0_sat_l(t,f,s) ∧ esp_entry(i,a,s)) ∧
    (∀ f s i b, kpair0_sat_l(t,f,s) → esp_entry(i,b,s) → esp_eq(b,a)) ∧
    ∀ p x y, esp_entry(a,x,p) → Nm_eval_d(p,t,y) → esp_eq(y,x)⟫

/-- 单点支撑项在任何覆盖该点的赋值下，返回该点上的值。 -/
theorem nm_seed_term_l {ω κ ℓ S G X a : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (ha : M.mem a ℓ)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (subX : M.MemberSubset κ X) :
    ∃ t, Nm_term_d Z ω ℓ G t ∧ Nm_point_term_d a t := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨n,succ,hn⟩ := hw.1.2 o ho
  obtain_dep ⟨f,ff,first⟩ := nm_first_coordinate_l Z space subX (hκ.transitive ω wκ o ho)
  obtain_dep ⟨s,fs,rows⟩ := ZF.exists_constantFunction Z I (source := n) ha
  obtain_dep ⟨t,ts⟩ := (I).total f s
  have one i (hi : M.mem i n) : i = o := by
    rcases (succ i).mp hi with h | h
    · exact (empty i h).elim
    · exact Z.1.eq_of_same_members i o h
  have inc : M.IsIncreasingOrdinalSequence I s n := ⟨⟨⟨hw.members_areOrdinals kp n hn,fs.1,fs.2.1⟩,
    fun _ _ _ ib => hℓ.mem (fs.output_mem_of_pairMember ib)⟩,fun i hi j hj ij => by
      simp only [one i hi,one j hj] at ij
      exact (empty o ij).elim⟩
  refine ⟨t,⟨f,s,n,ts,(funs f).mpr ff,hn,fn0_of_function_l kp fs,inc⟩,
    ⟨f,s,o,ts,(rows o a).mpr ⟨succ.predecessor_mem,rfl⟩⟩,?_,?_⟩
  · intro g v i b tv ib
    exact ((rows i b).mp ((kpair_injective_l M tv ts).2 ▸ ib)).2
  · intro p x y ax ev
    obtain_dep ⟨g,v,b,tv,by₀,read⟩ := ev
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tv ts
    have ox := (read o x).mpr ⟨a,(rows o a).mpr ⟨succ.predecessor_mem,rfl⟩,ax⟩
    obtain_dep ⟨_,_,fb⟩ := (space b).mp (ff.input_mem_of_pairMember by₀)
    exact ((first b y).mp by₀).2.elim (fun oy => fb.1.2 o y x oy ox) (fun h => (h.1 ⟨x,ox⟩).elim)

theorem Nm_point_term_d.support_l {a t f s : M.Domain} (h : Nm_point_term_d a t)
    (ts : KPair_d M t f s) {i b : M.Domain} (ib : Rd_entry_d i b s) : b = a := h.2.1 f s i b ts ib

/-- 同一坐标的两个投影项在原正规测度商中相等。 -/
theorem nm_point_compare_l {ω κ ℓ S G X U D a t u : M.Domain}
    (funs : M.IsFunctionSpace I G S X)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (top : M.mem κ U) (tt : Nm_term_d Z ω ℓ G t)
    (ht : Nm_point_term_d a t) (hu : Nm_point_term_d a u) : Nm_cmp_d Z U D t u := by
  obtain_dep ⟨f,s,i,ts,ia⟩ := ht.1
  obtain_dep ⟨g,r,_,ur,_⟩ := hu.1
  refine_pack ⟨κ,top,f,s,g,r,ts,ur,fun p pp tc uc x y tx uy => ?_⟩
  obtain_dep ⟨b,ab⟩ := tc i a ia
  have ex := ht.2.2 p b x ab tx
  have ey := hu.2.2 p b y ab uy
  have xx : M.mem x X := by
    obtain_dep ⟨h,v,_,tv,hG,_⟩ := tt
    obtain_dep ⟨h',v',w,tv',wx,_⟩ := tx
    exact ((funs h).mp hG).output_mem_of_pairMember ((kpair_injective_l M tv' tv).1 ▸ wx)
  exact (diag x y).mpr ⟨xx,ex.trans ey.symm⟩

set_predicate Nm_ground_term_d / nm_ground_term_m (S x t) in M :=
  ⟪∃ f s, kpair0_sat_l(t,f,s) ∧ Rs_const_d(S,x,f) ∧ ∀ i a, ¬ esp_entry(i,a,s)⟫

/-- 每个原对象用一个空支撑常值项表示。 -/
theorem nm_ground_term_l {ω ℓ S G X x : M.Domain} (hw : M.IsOmega ω)
    (funs : M.IsFunctionSpace I G S X) (hx : M.mem x X) :
    ∃ t, Nm_term_d Z ω ℓ G t ∧ Nm_ground_term_d S x t := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨f,ff,read⟩ := ZF.exists_constantFunction Z I (source := S) hx
  obtain_dep ⟨t,tf⟩ := (I).total f o
  have fn : Fn0_d o ℓ o := ⟨fun p hp => (empty p hp).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  have inc : M.IsIncreasingOrdinalSequence I o o := ⟨⟨Structure.IsSequenceOfLength.empty I empty,
    fun i hi => (empty i hi).elim⟩,fun i hi => (empty i hi).elim⟩
  exact_pack ⟨t,⟨f,o,o,tf,(funs f).mpr ff,ho,fn,inc⟩,f,o,tf,fun b hb => (read b x).mpr ⟨hb,rfl⟩,
    fun _ _ h => empty _ h.choose_spec.2⟩

theorem Nm_ground_term_d.supports_l {S x t A : M.Domain} (h : Nm_ground_term_d S x t) : Nm_supported_d A t := by
  obtain_dep ⟨f,s,ts,_,empty⟩ := h
  exact ⟨f,s,ts,fun i a ia => (empty i a ia).elim⟩

/-- 空前缀的任意项都在唯一空自变量处取原模型中的一个值。 -/
theorem nm_empty_ground_l {ω κ S G X o t : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (empty : ∀ x, ¬ M.mem x o) (term : Nm_term_d Z ω o G t) :
    ∃ x, M.mem x X ∧ ∀ p, Nm_eval_d p t x := by
  obtain_dep ⟨f,s,n,ts,hf,hn,fs,_⟩ := term
  have none i b (ib : Rd_entry_d i b s) := empty b (fs.bound_l ib).2
  have no i (hi : M.mem i n) : False := (fs.2.1 i hi).elim fun b hb => none i b hb.2
  have nEq : n = o := Z.1.eq_of_same_members n o (fun i => iff_of_false (no i) (empty i))
  have fn : Fn0_d o κ o := ⟨fun p hp => (empty p hp).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  have oS := (space o).mpr ⟨o,nEq ▸ hn,fn0_function_l (ZF.modelsKP Z) fn⟩
  obtain_dep ⟨x,hx,ox⟩ := ((funs f).mp hf).2.2 o oS
  exact ⟨x,hx,fun p => ⟨f,s,o,ts,ox,fun i y => iff_of_false (fun h => empty _ h.choose_spec.2)
    (fun ⟨a,ia,_⟩ => none i a ia)⟩⟩

theorem nm_component_ground_l {κ S G X A e D t x f : M.Domain}
    (funs : M.IsFunctionSpace I G S X) (h : Nm_ground_term_d S x t)
    (term : ∃ g s, KPair_d M t g s ∧ M.mem g G)
    (ff : M.IsSetFunctionFromTo I f D X)
    (rep : ∀ z y, Rd_entry_d z y f ↔ M.mem z D ∧ Nm_component_d κ A e t z y) : Rs_const_d D x f := by
  obtain_dep ⟨g,s,tg,gx,_⟩ := h
  obtain_dep ⟨g',s',tg',hf⟩ := term
  have hG := (kpair_injective_l M tg' tg).1 ▸ hf
  intro z hz
  obtain_dep ⟨y,_,zy⟩ := ff.2.2 z hz
  obtain_dep ⟨_,p,_,_,k,v,b,tk,by₀,_⟩ := (rep z y).mp zy
  have by₁ := (kpair_injective_l M tk tg).1 ▸ by₀
  have fn := (funs g).mp hG
  have eq := fn.1.2 b y x by₁ (gx b (fn.input_mem_of_pairMember by₁))
  exact eq ▸ zy

/-- 常值项的完整坐标代表仍为同一个常值函数。 -/
theorem nm_component_ground_rep_l {ω κ ℓ S G X A n e D t x : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (ht : Nm_term_d Z ω ℓ G t)
    (be : M.IsSetBijectionFromTo I e n A) (full : ∀ z, M.mem z D ↔ Fn0_d n κ z)
    (gt : Nm_ground_term_d S x t) : ∃ f, M.IsSetFunctionFromTo I f D X ∧ Rs_const_d D x f ∧
      ∀ z y, Rd_entry_d z y f ↔ M.mem z D ∧ Nm_component_d κ A e t z y := by
  have ⟨g,s,ts,_,empty⟩ := gt
  obtain_dep ⟨f,ff,read⟩ := nm_component_rep_l Z space funs ht be full
    (fun g' s' ts' i a ia => (empty i a ((kpair_injective_l M ts' ts).2 ▸ ia)).elim)
  exact ⟨f,ff,nm_component_ground_l Z funs gt (by obtain_dep ⟨g,s,_,ts,hg,_⟩ := ht; exact ⟨g,s,ts,hg⟩) ff read,read⟩

/-- 在追加标签的坐标图上，固定种子项恰为末坐标投影。 -/
theorem nm_component_last_rep_l {ω κ β S G X B n m v D r α : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (rt : Nm_term_d Z ω β G r) (bv : M.IsSetBijectionFromTo I v m B) (full : ∀ z, M.mem z D ↔ Fn0_d m κ z)
    (nv : Rd_entry_d n α v)
    (support : ∀ f s, KPair_d M r f s → ∀ i b, Rd_entry_d i b s → b = α)
    (value : ∀ p x y, Rd_entry_d α x p → Nm_eval_d p r y → y = x) :
    ∃ f, M.IsSetFunctionFromTo I f D X ∧ Nm_supported_d B r ∧
      (∀ z x, M.mem z D → Rd_entry_d n x z → Rd_entry_d z x f) ∧
      ∀ z x, Rd_entry_d z x f ↔ M.mem z D ∧ Nm_component_d κ B v r z x := by
  have aB := bv.1.1.output_mem_of_pairMember nv
  have cover f s (tr : KPair_d M r f s) i x (ix : Rd_entry_d i x s) : M.mem x B := (support f s tr i x ix).symm ▸ aB
  obtain_dep ⟨f,ff,read⟩ := nm_component_rep_l Z space funs rt bv full cover
  have ⟨g,s,_,tr,_,_⟩ := rt
  refine ⟨f,ff,⟨g,s,tr,cover g s tr⟩,fun z x hz nx => ?_,read⟩
  obtain_dep ⟨y,_,zy⟩ := ff.2.2 z hz
  obtain_dep ⟨_,p,_,rows,ev⟩ := (read z y).mp zy
  exact value p x y ((rows n α x nv).mp nx) ev ▸ zy

/-- 旧项沿忘去末坐标的实际投影复合，所得函数是同一项在新图上的代表。 -/
theorem nm_component_expand_last_l {ω κ β S G X A B n m e v P Q u f a : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (term : Nm_term_d Z ω β G u)
    (hm : M.SuccessorOf m n) (be : M.IsSetBijectionFromTo I e n A) (bv : M.IsSetBijectionFromTo I v m B)
    (ab : M.MemberSubset A B) (bβ : M.MemberSubset B β) (append : Nm_append_d Z n e a v)
    (fp : ∀ s, M.mem s P ↔ Fn0_d n κ s) (fq : ∀ z, M.mem z Q ↔ Fn0_d m κ z)
    (ff : Fn0_d P X f) (hs : Nm_supported_d A u)
    (rep : ∀ z x, Rd_entry_d z x f ↔ M.mem z P ∧ Nm_component_d κ A e u z x) :
    ∃ t g, Fn0_d Q P t ∧ (∀ z s b, M.mem z Q → M.mem s P → Nm_append_d Z n s b z → Rd_entry_d z s t) ∧
      Cp0_d Q P X t f g ∧ Nm_supported_d B u ∧
      ∀ z x, Rd_entry_d z x g ↔ M.mem z Q ∧ Nm_component_d κ B v u z x := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨h,t,fh,ids,ft,read,drop⟩ := nm_last_projection_l Z hm fp fq
  have labels := nm_append_prefix_l Z hm ids (fn0_of_function_l kp (be.1.1.mono_target_l I (fun x hx => bβ x (ab x hx)))) append
  obtain_dep ⟨g,cf⟩ := cp0_exists_l kp ft ff
  have ⟨f₀,s,t₀,cover⟩ := hs
  refine_pack ⟨t,g,ft,drop,cf,⟨f₀,s,t₀,fun i x ix => ab x (cover i x ix)⟩,?_⟩
  exact nm_component_project_rep_l Z space funs term be bv fh bβ labels fq ft (fun z r h => ((read z r).mp h).2)
    (fun f s tf i x ix => cover i x ((kpair_injective_l M tf t₀).2 ▸ ix)) ff cf rep

end YesMetaZFC.SetTheory.LargeCardinal
