import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.NamedLevels

/-! # 可预测位置集的完整分类

外部集合 S 能成为某条泛型枝在固定有限参数下的可预测位置集，
恰好当 S 是一个有界的旧函数标准截面预像。
允许在准确命中和提供上界之间，任选一份地面的接受关系。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project SetTheory.Internal Multiverse FirstOrderSemantics
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- r 为地面总函数。S 是标准截面在 r 下的预像，并有内部上界。 -/
defₛ CutRead_l (ω : M.Domain) (S : M.Domain → Prop) : Prop :=
  ∃ r m, M.IsSetFunctionFromTo I r ω ω ∧ M.mem m ω ∧
    (∀ i, S i → M.mem i m) ∧ ∀ i, S i ↔ ∃ j, M.PairMember I i j r ∧ Std_d j

/-- 允许任何旧接受关系，只要答准必被接受、严格低估必被拒绝。 -/
defₛ Accept_l (ω T : M.Domain) : Prop :=
  (∀ k, M.mem k ω → M.PairMember I k k T) ∧
    ∀ k y, M.mem k ω → M.mem y ω → M.PairMember I k y T → ¬ M.mem y k

variable {Δ : Logic.FirstOrder.SortContext ℒ}

/-- 预测器依赖此前全部历史，允许不同位置由不同标准公式见证。 -/
defₛ Observable_l (ω J F X T : M.Domain) (η : Logic.FirstOrder.Env (model_l M) [] Δ)
    (U : M.Domain → Prop) (i : M.Domain) : Prop :=
  ∃ t k, Lp_step_l I ω J F U i t k ∧
    ∃ g, Named_l η X g ∧ ∃ y, M.PairMember I t y g ∧ M.PairMember I k y T

variable {I} {ω J F B R X T V : M.Domain} {U : M.Domain → Prop}

/-- 准确命中和给出上界分别有一张实际的地面接受表。 -/
theoremₛ comparisons_l (z : M.Models ZF) (hw : M.IsOmega ω)
    (I : kpair_convention_l.Interpretation M) :
    ∃ D B, Accept_l I ω D ∧ Accept_l I ω B ∧
      (∀ k y, M.mem k ω → M.mem y ω → (M.PairMember I k y D ↔ k = y)) ∧
      (∀ k y, M.mem k ω → M.mem y ω → (M.PairMember I k y B ↔ M.mem k y ∨ k = y)) := by
  letₛ D := ⟪k,y ∈ ω | k = y⟫ using I with hD, exact'
  letₛ A := ⟪k,y ∈ ω | k ∈ y ∨ k = y⟫ using I with hA, upper
  have ord := hw.isOrdinal (ZF.modelsKP z)
  have ir := KP.mem_irrefl_d (ZF.modelsKP z)
  refine ⟨D,A,⟨fun k h => (exact' _ _).mpr ⟨h,h,rfl⟩,?_⟩,
    ⟨fun k h => (upper _ _).mpr ⟨h,h,Or.inr rfl⟩,?_⟩,
    fun k y a b => (exact' k y).trans ⟨fun h => h.2.2,fun h => ⟨a,b,h⟩⟩,
    fun k y a b => (upper k y).trans ⟨fun h => h.2.2,fun h => ⟨a,b,h⟩⟩⟩
  · intro k y _ _ p
    obtain rfl := ((exact' _ _).mp p).2.2
    exact ir _
  · intro k y hk _ p yk
    rcases ((upper _ _).mp p).2.2 with ky | rfl
    · exact ir _ ((ord.mem hk).transitive y yk k ky)
    · exact ir _ yk

/-- 将内部关系表的“某一标准列命中”改为旧函数。非空行取最小列，
空行填一个固定非标准数，不在分离公式中查询标准性。 -/
private theorem least_column_l (Z : M.Models ZFC) (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω)
    {S : M.Domain → Prop} {m} (hm : M.mem m ω) (bound : ∀ i, S i → M.mem i m)
    (read : ∀ i, S i ↔ ∃ j, M.PairMember I i j V ∧ Std_d j) : CutRead_l I ω S := by
  have z := ZFC.models_zf_l Z
  have kp := ZF.modelsKP z
  have ord := hw.isOrdinal kp
  obtain ⟨⟨c,wc⟩,nc⟩ := omega_nonstd_l ns
  letₛ A := ⟪i,j ∈ (ω ∪ ω as Y) |
    (⟨i,j⟩[_] ∈ V ∧ ∀ b ∈ ω, ⟨i,b⟩[_] ∈ V → j ∈ b ∨ j = b) ∨
      (j = c ∧ ∀ b ∈ ω, ¬ ⟨i,b⟩[_] ∈ V)⟫ using I with hA, rel
  obtain ⟨r,fn,sel⟩ := pick_l Z hY rel (X := ω) (Y := ω) (by
    intro i _
    letₛ D := ⟪j ∈ ω | ⟨i,j⟩[_] ∈ V⟫ using I
    have sub : M.MemberSubset D ω := fun y h => ((hD y).mp h).1
    by_cases h : ∃ j, M.mem j D
    · obtain ⟨j,b,least⟩ := ord.wellOrder.least D sub h
      refine ⟨j,sub _ b,Or.inl ⟨((hD j).mp b).2,?_⟩⟩
      intro u hu v
      rcases least u ((hD _).mpr ⟨hu,v⟩) with eq | lt
      · exact Or.inr (z.1.eq_of_same_members _ _ eq)
      · exact Or.inl lt
    · exact ⟨c,wc,Or.inr ⟨rfl,fun j w e => h ⟨j,(hD _).mpr ⟨w,e⟩⟩⟩⟩)
  refine ⟨r,m,fn,hm,bound,fun i => ?_⟩
  constructor
  · intro h
    obtain ⟨j,p,s⟩ := (read i).mp h
    obtain ⟨n,nj⟩ := s
    have jw := num_mem_l z.1 hw nj
    obtain ⟨l,_,q⟩ := fn.2.2 i (ord.transitive m hm i (bound i h))
    have min := (sel _ _ q).resolve_right (fun bad => bad.2 _ jw p)
    have std : Std_d j := ⟨n,nj⟩
    exact ⟨l,q,(min.2 j jw p).elim (fun u => std.down_l z.1 u) (fun e => e.symm ▸ std)⟩
  · rintro ⟨j,q,std⟩
    exact (read i).mpr ⟨j,((sel _ _ q).resolve_right (fun h => nc (h.1 ▸ std))).1,std⟩

namespace Lv_site_d
variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
  (all : Lp_family_d I ω J F B) (sat : Mv_saturated_d (model_l M))
  (space : M.IsFunctionSpace I X F ω)
  (η : Logic.FirstOrder.Env (model_l M) [] Δ) (accept : Accept_l I ω T)
include Z site all sat space accept

/-- 用一份起点以前的完整历史和公式索引表，记录全部可接受的回答。 -/
theoremₛ observable_cut_l (G : Generic_d M B R B U) :
    CutRead_l I ω (Observable_l I ω J F X T η U) := by
  have z := ZFC.models_zf_l Z
  have kp := ZF.modelsKP z
  have ord := site.1.isOrdinal kp
  obtain ⟨m,hm,tail⟩ := site.named_tail_l Z all G sat η space
  have bound i (vis : Observable_l I ω J F X T η U i) : M.mem i m := by
    obtain ⟨t,k,h,g,named,y,out,yes⟩ := vis
    have kw := (h.history_l site Z).2.1
    have yw := ((space _).mp named.1).output_mem_of_pairMember out
    exact Classical.byContradiction fun late =>
      accept.2 k y kw yw yes (tail i t k h late g named y out)
  obtain ⟨D,idx⟩ := FiniteTests.indexed_l z site.1 I sat η X
  obtain ⟨_,_,P,p,r,b,d,_⟩ := site.step_exists_l Z all G hm
  obtain ⟨n,hn,fn⟩ := (site.2.2.2.1 r).mp (b.1.1 _ b.2.1)
  letₛ V := ⟪i,j ∈ ω | i ∈ m ∧ ∃ t ∈ F, Formula.satisfies_isRestriction_iff(t,r,i) ∧
    ∃ k y, ⟨i,k⟩[_] ∈ r ∧ Lp_cell_d(X,D,t,j,y) ∧ ⟨k,y⟩[_] ∈ T⟫ using I with hV, rel
  apply least_column_l Z site.1 (gh_nonstandard_l kp site.1 sat) (V := V) hm bound
  intro i
  constructor
  · intro vis
    have im := bound _ vis
    obtain ⟨t,k,h,g,named,y,out,yes⟩ := vis
    obtain ⟨j,sj,one⟩ := (idx g).mpr named
    obtain ⟨jnum,hnum⟩ := sj
    have jw := num_mem_l z.1 site.1 hnum
    obtain ⟨l,_,v⟩ := fn.2.2 i ((ord.mem hn).transitive m (fn.input_mem_of_pairMember d) i im)
    letₛ u := ⟪r ↾ i⟫ using I
    have step : Lp_step_l I ω J F U i u l := ⟨P,p,r,b,v,hu⟩
    obtain ⟨rfl,rfl⟩ := h.unique_l Z site all G step
    obtain ⟨hi,_,ft,_⟩ := h.history_l site Z
    exact ⟨j,(rel _ _).mpr ⟨hi,jw,im,_,ft,hu,_,y,v,⟨g,named.1,one,out⟩,yes⟩,⟨jnum,hnum⟩⟩
  · rintro ⟨j,e,sj⟩
    obtain ⟨_,_,_,t,_,cut,k,y,v,⟨g,_,one,out⟩,yes⟩ := (rel _ _).mp e
    exact ⟨t,k,⟨P,p,r,b,v,cut⟩,g,(idx g).mp ⟨j,sj,one⟩,y,out,yes⟩

/-- 正反两向同用一个指定的地模型、规则参数和接受关系。
左边的 S 可以是外部集合，右边只允许一个有内部代码的读取函数。 -/
theoremₛ observable_iff_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (S : M.Domain → Prop) :
    (∃ U, Generic_d M B R B U ∧ ∀ i, S i ↔ Observable_l I ω J F X T η U i) ↔
      CutRead_l I ω S := by
  constructor
  · rintro ⟨U,G,get⟩
    have eq : S = Observable_l I ω J F X T η U := funext fun i => propext (get i)
    rw [eq]
    exact site.observable_cut_l Z all sat space η accept G
  · rintro ⟨r,m,code,hm,bound,eq⟩
    obtain ⟨U,G,run⟩ := site.named_schedule_l Z all count sat space η code hm (by
      intro i j ij std
      exact bound i ((eq i).mpr ⟨j,ij,std⟩))
    refine ⟨U,G,fun i => ?_⟩
    constructor
    · intro yes
      obtain ⟨j,ij,std⟩ := (eq i).mp yes
      obtain ⟨t,k,step⟩ := site.step_exists_l Z all G (code.input_mem_of_pairMember ij)
      obtain ⟨g,named,out⟩ := (run _ _ _ step _ ij).1.mp std
      exact ⟨t,k,step,g,named,k,out,accept.1 k (step.history_l site Z).2.1⟩
    · rintro ⟨t,k,step,g,named,y,out,ok⟩
      obtain ⟨hi,hk,_,_⟩ := step.history_l site Z
      obtain ⟨j,_,ij⟩ := code.2.2 i hi
      have hy := ((space _).mp named.1).output_mem_of_pairMember out
      apply (eq i).mpr
      exact ⟨j,ij,Classical.byContradiction fun ns => accept.2 k y hk hy ok
        ((run _ _ _ step _ ij).2 ns g named y out)⟩

end Lv_site_d

end YesMetaZFC.Model.Forcing.Internal.Laver
