import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Named

/-! # 每个标准编号在历史 t 上给出的最大预测

使用递归饱和性给出的索引关系 D。保留仅有一个预测器的行，
对截至 j 的所有有效行在 t 上求最大值，空表默认零。
每个标准级的值仍是某条可定义规则的答案。每个非标准级
同时覆盖全部标准规则及其逐点后继，因此严格高于所有标准答案。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project SetTheory.Internal Multiverse FirstOrderSemantics
universe u
variable {M : Structure.{u}}
variable (I : kpair_convention_l.Interpretation M)

set_predicate Lp_cell_d / lp_cell_m (X D t i y) in M using I :=
  ⟪∃ g ∈ X, (Formula.satisfies_orderedPairMem_iff(i,g,D) ∧
    ∀ p, Formula.satisfies_orderedPairMem_iff(i,p,D) → Formula.satisfies_extensionalEq_iff_eq(p,g)) ∧
    Formula.satisfies_orderedPairMem_iff(t,y,g)⟫

set_predicate Lp_peak_d / lp_peak_m (X D t j y) in M using I :=
  ⟪((∀ u, u ∉ y) ∨ ∃ i, (i ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧ Lp_cell_d(X,D,t,i,y)) ∧
    ∀ i x, (i ∈ j ∨ Formula.satisfies_extensionalEq_iff_eq(i,j)) → Lp_cell_d(X,D,t,i,x) → (x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

variable {I} {ω F X D t i j y k : M.Domain}

private theorem cell_unique_l (space : M.IsFunctionSpace I X F ω)
    (a : Lp_cell_d I X D t i y) (b : Lp_cell_d I X D t i k) : y = k := by
  obtain ⟨g,gx,one,u⟩ := a
  obtain ⟨p,_,two,v⟩ := b
  have e := one.2 p two.1
  subst p
  exact ((space _).mp gx).1.2 _ _ _ u v

private theorem peak_exists_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (space : M.IsFunctionSpace I X F ω) (hj : M.mem j ω) (t D : M.Domain) :
    ∃ y, M.mem y ω ∧ Lp_peak_d I X D t j y := by
  have z := ZFC.models_zf_l Z
  have ord := hw.isOrdinal (ZF.modelsKP z)
  obtain ⟨l,sl,hl⟩ := hw.1.2 j hj
  have idx i : M.mem i l ↔ M.mem i j ∨ i = j :=
    (sl i).trans (or_congr Iff.rfl ⟨fun a => z.1.eq_of_same_members i j a,fun e => by
      subst i
      exact fun _ => Iff.rfl⟩)
  have out {u x} (p : Lp_cell_d I X D t u x) : M.mem x ω := by
    obtain ⟨g,gx,_,e⟩ := p
    exact ((space _).mp gx).output_mem_of_pairMember e
  letₛ S := ⟪i ∈ l | ∃ y, Lp_cell_d(X,D,t,i,y)⟫ using I
  letₛ T := ⟪y ∈ ω | ∃ i ∈ l, Lp_cell_d(X,D,t,i,y)⟫ using I
  letₛ A := ⟪i,y ∈ (S ∪ T as V) | Lp_cell_d(X,D,t,i,y)⟫ using I with hA, rel
  obtain ⟨g,fn,val⟩ := pick_l Z hV rel (by
    intro i si
    obtain ⟨il,y,p⟩ := (hS i).mp si
    exact ⟨y,(hT _).mpr ⟨out p,i,il,p⟩,p⟩)
  have sf : Finite_d I ω S :=
    ⟨l,hl,ZF.exists_inclusionInjection z I (fun x h => ((hS x).mp h).1)⟩
  have tf := ZF.finite_image_l I z hw sf fn (by
    intro y yt
    obtain ⟨_,i,il,p⟩ := (hT _).mp yt
    have si := (hS i).mpr ⟨il,y,p⟩
    obtain ⟨k,_,ik⟩ := fn.2.2 _ si
    exact ⟨i,si,cell_unique_l space (val _ _ ik) p ▸ ik⟩)
  obtain ⟨o,zero,ho⟩ := hw.1.1
  letₛ E := ⟪T ∪ {o}⟫
  have fin := ZF.finite_insert_l I z hw tf hE
  have sub : M.MemberSubset E ω := by
    intro y e
    rcases (hE _).mp e with h | rfl
    · exact ((hT _).mp h).1
    · exact ho
  obtain ⟨y,ey,big⟩ := ZF.finite_max_l I z hw ord fin sub ⟨o,(hE _).mpr (Or.inr rfl)⟩
  refine ⟨y,sub _ ey,?_,fun i x a p => big x ((hE _).mpr (Or.inl
    ((hT _).mpr ⟨out p,i,(idx i).mpr a,p⟩)))⟩
  rcases (hE _).mp ey with h | rfl
  · obtain ⟨_,i,il,p⟩ := (hT _).mp h
    exact Or.inr ⟨i,(idx i).mp il,p⟩
  · exact Or.inl zero

variable {Δ : Logic.FirstOrder.SortContext ℒ}

theoremₛ named_levels_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (model_l M)) (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    (space : M.IsFunctionSpace I X F ω) :
    ∃ L, Levels_l M ω F L ∧
      (∀ t j y, Std_d j → Lc_val_d M L t j y →
        ∃ g, Named_l η X g ∧ M.PairMember I t y g) ∧
      ∀ g, Named_l η X g → ∃ j, M.mem j ω ∧ Std_d j ∧
        ∀ t x, M.mem t F → M.PairMember I t x g → ∃ y, Lc_val_d M L t j y ∧ M.mem x y := by
  let z := ZFC.models_zf_l Z
  let kp := ZF.modelsKP z
  let K := kpair_interpretation_l M z.1 (KP.exists_pair kp)
  obtain ⟨D,code⟩ := FiniteTests.indexed_l z hw I sat η X
  letₛ Y := ⟪ω × ω⟫ using K
  letₛ L := ⟪t,u ∈ (F ∪ Y as V) | t ∈ F ∧ u ∈ Y ∧
    ∃ j y, kpair_sat_l(u,j,y) ∧ Lp_peak_d[I] (X,D,t,j,y)⟫ using K with hL,rel
  have val := table_l z (P := fun t j y => Lp_peak_d I X D t j y) hY hV rel
  have total t (ft : M.mem t F) j (wj : M.mem j ω) :
      ∃ y, M.mem y ω ∧ Lc_val_d M L t j y := by
    obtain ⟨y,hy,p⟩ := peak_exists_l Z hw space wj t D
    exact ⟨y,hy,(val _ _ _).mpr ⟨ft,wj,hy,p⟩⟩
  have named t j y (std : Std_d j) (entry : Lc_val_d M L t j y) :
      ∃ g, Named_l η X g ∧ M.PairMember I t y g := by
    obtain ⟨ft,_,_,source,_⟩ := (val _ _ _).mp entry
    rcases source with empty | ⟨i,le,g,_,one,ty⟩
    · obtain ⟨g,a,zero⟩ := named_zero_l Z hw η space
      obtain ⟨u,_,p⟩ := ((space _).mp a.1).2.2 t ft
      have eq := z.1.eq_of_same_members u y (fun x => iff_of_false (zero _ _ p x) (empty x))
      exact ⟨g,a,eq ▸ p⟩
    · have st : Std_d i := le.elim (fun h => std.down_l z.1 h) (fun h => h.symm ▸ std)
      exact ⟨g,(code _).mp ⟨i,st,one⟩,ty⟩
  have higher g (a : Named_l η X g) :
      ∃ i, M.mem i ω ∧ Std_d i ∧ ∀ t x, M.PairMember I t x g →
        ∀ j y, (M.mem i j ∨ i = j) → Lc_val_d M L t j y → M.mem x y := by
    obtain ⟨h,b,inc⟩ := a.successor_l Z hw space
    obtain ⟨i,si,one⟩ := (code h).mpr b
    obtain ⟨n,ni⟩ := si
    refine ⟨i,num_mem_l z.1 hw ni,⟨n,ni⟩,?_⟩
    intro t x tx j y le entry
    obtain ⟨u,tu,su⟩ := inc.2.1 t x tx
    obtain ⟨_,_,hy,_,maximal⟩ := (val _ _ _).mp entry
    rcases maximal i u le ⟨h,b.1,one,tu⟩ with uy | rfl
    · exact ((hw.isOrdinal kp).mem hy).transitive u uy x su.predecessor_mem
    · exact su.predecessor_mem
  refine ⟨L,⟨total,?_⟩,named,?_⟩
  · intro t _ i j _ wj si nj y k p q
    obtain ⟨g,a,ty⟩ := named t i y si p
    obtain ⟨b,_,sb,hi⟩ := higher g a
    exact hi _ _ ty j k (Or.inl (ns_above_l kp hw wj nj sb)) q
  · intro g a
    obtain ⟨i,wi,si,hi⟩ := higher g a
    refine ⟨i,wi,si,fun t x ft tx => ?_⟩
    obtain ⟨y,_,v⟩ := total t ft i wi
    exact ⟨y,v,hi _ _ tx _ _ (Or.inr rfl) v⟩

variable {J B R L r m : M.Domain}
variable {η : Logic.FirstOrder.Env (model_l M) [] Δ}

/-- 早期有某条由 η 唯一指定的规则精确答中，晚期则所有这样的规则都严格低估。 -/
defₛ Boundary_l (I : kpair_convention_l.Interpretation M)
    (η : Logic.FirstOrder.Env (model_l M) [] Δ) (X t k : M.Domain) (p : Prop) : Prop :=
  (p ↔ ∃ g, Named_l η X g ∧ M.PairMember I t k g) ∧
  (¬p → ∀ g, Named_l η X g → ∀ y, M.PairMember I t y g → M.mem y k)

private theorem boundary_l (K : M.Models KP) (hw : M.IsOmega ω)
    (named : ∀ t j y, Std_d j → Lc_val_d M L t j y →
        ∃ g, Named_l η X g ∧ M.PairMember I t y g)
    (above : ∀ g, Named_l η X g → ∃ j, M.mem j ω ∧ Std_d j ∧
        ∀ t x, M.mem t F → M.PairMember I t x g → ∃ y, Lc_val_d M L t j y ∧ M.mem x y)
    (ft : M.mem t F) (hk : M.mem k ω)
    (early : Std_d j → Lc_val_d M L t j k)
    (late : ¬Std_d j → ∀ i y, M.mem i ω → Std_d i → Lc_val_d M L t i y → M.mem y k) :
    Boundary_l I η X t k (Std_d j) := by
  have top (ns : ¬Std_d j) g (a : Named_l η X g) y (ty : M.PairMember I t y g) : M.mem y k := by
    obtain ⟨i,w,s,b⟩ := above g a
    obtain ⟨u,r,v⟩ := b t y ft ty
    exact ((hw.isOrdinal K).mem hk).transitive u (late ns i u w s r) y v
  refine ⟨⟨fun h => named _ _ _ h (early h),?_⟩,top⟩
  rintro ⟨g,a,tk⟩
  exact Classical.byContradiction fun ns => KP.mem_irrefl_d K k (top ns g a k tk)

variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
  (all : Lp_family_d I ω J F B) (count : ∃ d : Nat → M.Domain, Function.Surjective d)
  (sat : Mv_saturated_d (model_l M))
  (space : M.IsFunctionSpace I X F ω)
include Z site all count sat space

/-- 任意旧函数的标准截面预像，只要有界，就能精确安排为可预测位置。
时刻表 r 只用于安排泛型，不加入观察者的参数。 -/
theoremₛ Lv_site_d.named_schedule_l (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    (code : M.IsSetFunctionFromTo I r ω ω) (hm : M.mem m ω)
    (bounded : ∀ i j, M.PairMember I i j r → Std_d j → M.mem i m) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      ∀ j, M.PairMember I i j r → Boundary_l I η X t k (Std_d j) := by
  obtain ⟨L,lev,named,above⟩ := named_levels_l Z site.1 sat η space
  obtain ⟨U,G,run⟩ := site.prescribe_levels_l Z all count lev code hm bounded
  refine ⟨U,G,fun i t k h j ij => ?_⟩
  obtain ⟨_,hk,ft,_⟩ := h.history_l site Z
  obtain ⟨early,late⟩ := run i t k h j ij
  exact boundary_l (ZF.modelsKP (ZFC.models_zf_l Z)) site.1 named above ft hk early late

/-- 取标准截面本身为分界。没有最后一个标准位置，也没有最早的非标准位置。 -/
theoremₛ Lv_site_d.named_standard_cut_l (η : Logic.FirstOrder.Env (model_l M) [] Δ) :
    ∃ U, Generic_d M B R B U ∧ ∀ i t k, Lp_step_l I ω J F U i t k →
      Boundary_l I η X t k (Std_d i) := by
  let kp := ZF.modelsKP (ZFC.models_zf_l Z)
  obtain ⟨L,lev,named,above⟩ := named_levels_l Z site.1 sat η space
  obtain ⟨U,G,run⟩ := site.standard_cut_l Z all count (gh_nonstandard_l kp site.1 sat) lev
  refine ⟨U,G,fun i t k h => ?_⟩
  obtain ⟨_,hk,ft,_⟩ := h.history_l site Z
  obtain ⟨early,_,late⟩ := run i t k h
  exact boundary_l kp site.1 named above ft hk early late

end YesMetaZFC.Model.Forcing.Internal.Laver
