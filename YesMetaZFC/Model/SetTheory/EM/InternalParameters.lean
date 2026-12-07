import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部有限项的带标记参数模板

头部和尾部只通过实际函数图替换。整个模板长度和每一个序数槽号均是模型内
自然数，因而适用于外部可能非标准的项码。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Ep_alphabet_d (ω B A o p : M.Domain) : Prop where
  distinct : o ≠ p
  read : ∀ x, M.mem x A ↔
    (∃ b, M.mem b B ∧ KPair_d M x o b) ∨ (∃ i, M.mem i ω ∧ KPair_d M x p i)

theorem ep_alphabet_l (z : M.Models ZF) {ω B : M.Domain} (hw : M.IsOmega ω) :
    ∃ A o p, Ep_alphabet_d ω B A o p ∧ M.mem o ω ∧ M.mem p ω := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,succ,hp⟩ := hw.1.2 o ho
  obtain ⟨C₀,c₀⟩ := ZF.exists_cartesianRow z I o B
  obtain ⟨C₁,c₁⟩ := ZF.exists_cartesianRow z I p ω
  obtain_dep ⟨A,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP z) C₀ C₁
  exact_pack ⟨A,o,p,⟨fun eq => KP.mem_irrefl_d (ZF.modelsKP z) o (eq.symm ▸ succ.predecessor_mem),
    fun x => (union x).trans (or_congr (c₀ x) (c₁ x))⟩,ho,hp⟩

theorem Ep_alphabet_d.bound_l (z : M.Models ZF) {ω B A o p μ : M.Domain}
    (hw : M.IsOmega ω) (alphabet : Ep_alphabet_d ω B A o p) (ho : M.mem o ω) (hp : M.mem p ω)
    (hμ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP z)) ω μ)
    (hB : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) B μ) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) A μ := by
  let I := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨b,ib⟩ := hB
  obtain_dep ⟨w,iw⟩ := hμ.2
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct z I ω μ
  let σ : Env M 4 := ⟨fun i => [o,p,b,w].get i,fun _ => o⟩
  let x : Term 6 := .bound 1
  let y : Term 6 := .newest
  let o₀ : Term 6 := .bound 2
  let p₀ : Term 6 := .bound 3
  let b₀ : Term 6 := .bound 4
  let w₀ : Term 6 := .bound 5
  let φ : BinarySchema 4 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,x,y,o₀,p₀,b₀,w₀]] set[6] ⟪∃ a ξ,
      (⌜kpair0_m⌝ₚ(⌜x⌝ₛ,⌜o₀⌝ₛ,a) ∧ ⌜rd_entry0_m⌝ₚ(a,ξ,⌜b₀⌝ₛ) ∧ ⌜kpair0_m⌝ₚ(⌜y⌝ₛ,⌜o₀⌝ₛ,ξ)) ∨
      (⌜kpair0_m⌝ₚ(⌜x⌝ₛ,⌜p₀⌝ₛ,a) ∧ ⌜rd_entry0_m⌝ₚ(a,ξ,⌜w₀⌝ₛ) ∧ ⌜kpair0_m⌝ₚ(⌜y⌝ₛ,⌜p₀⌝ₛ,ξ))⟫ }
  have read x y : φ.denote σ x y ↔ ∃ a ξ,
      (KPair_d M x o a ∧ Rd_entry_d a ξ b ∧ KPair_d M y o ξ) ∨
      (KPair_d M x p a ∧ Rd_entry_d a ξ w ∧ KPair_d M y p ξ) := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  have same {x y y' tag a a' ξ ξ' : M.Domain} {f : M.Domain}
      (fn : M.IsSetFunction I f) (xa : KPair_d M x tag a) (xa' : KPair_d M x tag a')
      (aξ : Rd_entry_d a ξ f) (aξ' : Rd_entry_d a' ξ' f)
      (yo : KPair_d M y tag ξ) (y'o : KPair_d M y' tag ξ') : y = y' := by
    obtain ⟨_,rfl⟩ := kpair_injective_l M xa xa'
    obtain rfl := fn.2 a ξ ξ' aξ aξ'
    exact I.unique yo y'o
  have total x (hx : M.mem x A) : ∃ y, φ.denote σ x y := by
    rcases (alphabet.read x).mp hx with ⟨a,ha,pair⟩ | ⟨a,ha,pair⟩
    · obtain_dep ⟨ξ,_,edge⟩ := ib.1.2.2 a ha
      obtain_dep ⟨y,out⟩ := I.total o ξ
      exact ⟨y,(read x y).mpr ⟨a,ξ,Or.inl ⟨pair,edge,out⟩⟩⟩
    · obtain_dep ⟨ξ,_,edge⟩ := iw.1.2.2 a ha
      obtain_dep ⟨y,out⟩ := I.total p ξ
      exact ⟨y,(read x y).mpr ⟨a,ξ,Or.inr ⟨pair,edge,out⟩⟩⟩
  obtain_dep ⟨f,ff,spec⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ σ (source := A) (target := P) total (by
    intro x _ y y' hy hy'
    obtain_dep ⟨a,ξ,h⟩ := (read x y).mp hy
    obtain_dep ⟨a',ξ',h'⟩ := (read x y').mp hy'
    rcases h with ⟨l,e,r⟩ | ⟨l,e,r⟩ <;> rcases h' with ⟨l',e',r'⟩ | ⟨l',e',r'⟩
    · exact same ib.1.1 l l' e e' r r'
    · exact (alphabet.distinct (kpair_injective_l M l l').1).elim
    · exact (alphabet.distinct (kpair_injective_l M l' l).1).elim
    · exact same iw.1.1 l l' e e' r r') (by
    intro x y _ hy
    obtain_dep ⟨a,ξ,h⟩ := (read x y).mp hy
    rcases h with ⟨_,e,r⟩ | ⟨_,e,r⟩
    · exact (prod y).mpr ⟨o,ho,ξ,ib.1.output_mem_of_pairMember e,r⟩
    · exact (prod y).mpr ⟨p,hp,ξ,iw.1.output_mem_of_pairMember e,r⟩)
  have inv {x x' y tag a a' ξ ξ' f D : M.Domain} (inj : M.IsSetInjectionFromTo I f D μ)
      (xa : KPair_d M x tag a) (xa' : KPair_d M x' tag a')
      (aξ : Rd_entry_d a ξ f) (aξ' : Rd_entry_d a' ξ' f)
      (yo : KPair_d M y tag ξ) (y'o : KPair_d M y tag ξ') : x = x' := by
    obtain ⟨_,rfl⟩ := kpair_injective_l M yo y'o
    obtain rfl := inj.2 a a' ξ aξ aξ'
    exact I.unique xa xa'
  have fInj : M.IsSetInjectionFromTo I f A P := ⟨ff,by
    intro x x' y xy x'y
    obtain_dep ⟨a,ξ,h⟩ := (read x y).mp ((spec x y).mp xy).2
    obtain_dep ⟨a',ξ',h'⟩ := (read x' y).mp ((spec x' y).mp x'y).2
    rcases h with ⟨l,e,r⟩ | ⟨l,e,r⟩ <;> rcases h' with ⟨l',e',r'⟩ | ⟨l',e',r'⟩
    · exact inv ib l l' e e' r r'
    · exact (alphabet.distinct (kpair_injective_l M r r').1).elim
    · exact (alphabet.distinct (kpair_injective_l M r' r).1).elim
    · exact inv iw l l' e e' r r'⟩
  obtain_dep ⟨j,jInj⟩ := ZF.infinite_product_l I z hw hμ hμ.2
    (ZF.exists_inclusionInjection z I (source := μ) (fun _ h => h)) prod
  exact ZF.exists_compositionInjection z I fInj jInj

set_predicate Ep_read_d / ep_read_m (o p s a x) in M :=
  ⟪kpair0_sat_l(a, o, x) ∨ (∃ j, kpair0_sat_l(a, p, j) ∧ rd_entry0_sat_l(j, x, s))⟫


set_predicate Ep_inst_d / ep_inst_m (o p w s t) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i, x, t) ↔ (∃ a, rd_entry0_sat_l(i, a, w) ∧ ep_read_sat_l(o, p, s, a, x))⟫


theorem Ep_inst_d.exists_l (z : M.Models ZF) {ω B A o p w s m n X : M.Domain}
    (alphabet : Ep_alphabet_d ω B A o p) (sub : M.MemberSubset B X)
    (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) w m A)
    (tuple : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) s n X)
    (bound : ∀ i a j, Rd_entry_d i a w → KPair_d M a p j → M.mem j n) :
    ∃ t, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t m X ∧ Ep_inst_d o p w s t := by
  let I := kp_pair_l (ZF.modelsKP z)
  let σ : Env M 4 := ⟨fun i => [o,p,w,s].get i,fun _ => o⟩
  let φ : BinarySchema 4 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 5))
    (ep_read_m (.bound 3) (.bound 4) (.bound 6) .newest (.bound 1))) }
  have read i x : φ.denote σ i x ↔ ∃ a, Rd_entry_d i a w ∧ Ep_read_d o p s a x := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l z.1,ep_read_sat_l z.1]
    rfl
  obtain_dep ⟨t,fn,spec⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ σ (source := m) (target := X) (by
    intro i hi
    obtain_dep ⟨a,ha,ia⟩ := word.2.2 i hi
    rcases (alphabet.read a).mp ha with ⟨x,_,ax⟩ | ⟨j,_,aj⟩
    · exact ⟨x,(read i x).mpr ⟨a,ia,Or.inl ax⟩⟩
    · obtain_dep ⟨x,_,jx⟩ := tuple.2.2 j (bound i a j ia aj)
      exact ⟨x,(read i x).mpr ⟨a,ia,Or.inr ⟨j,aj,jx⟩⟩⟩) (by
    intro i _ x y hx hy
    obtain_dep ⟨a,ia,ax⟩ := (read i x).mp hx
    obtain_dep ⟨b,ib,by₀⟩ := (read i y).mp hy
    obtain rfl := word.1.2 i a b ia ib
    rcases ax with ax | ⟨j,aj,jx⟩ <;> rcases by₀ with ay | ⟨l,al,ly⟩
    · exact (kpair_injective_l M ax ay).2
    · exact (alphabet.distinct (kpair_injective_l M ax al).1).elim
    · exact (alphabet.distinct (kpair_injective_l M ay aj).1).elim
    · obtain ⟨_,rfl⟩ := kpair_injective_l M aj al
      exact tuple.1.2 j x y jx ly) (by
    intro i x _ hx
    obtain_dep ⟨a,ia,ax⟩ := (read i x).mp hx
    rcases ax with ax | ⟨j,_,jx⟩
    · rcases (alphabet.read a).mp (word.output_mem_of_pairMember ia) with ⟨y,hy,ay⟩ | ⟨j,_,aj⟩
      · exact sub x ((kpair_injective_l M ax ay).2.symm ▸ hy)
      · exact (alphabet.distinct (kpair_injective_l M ax aj).1).elim
    · exact tuple.output_mem_of_pairMember jx)
  refine ⟨t,fn,fun i x => (spec i x).trans ((and_congr_right fun _ => read i x).trans ⟨And.right,?_⟩)⟩
  rintro ⟨a,ia,ax⟩
  exact ⟨word.input_mem_of_pairMember ia,a,ia,ax⟩

/-- 从实际参数列抽取带标记的模板。基集参数优先原样保留，没有选取函数。 -/
theorem ep_abstract_l (z : M.Models ZF) {ω B A o p s t m n X : M.Domain}
    (alphabet : Ep_alphabet_d ω B A o p) (hω : M.MemberSubset n ω)
    (tuple : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) s n X)
    (params : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t m X)
    (cover : ∀ i x, Rd_entry_d i x t → M.mem x B ∨ ∃ j, Rd_entry_d j x s) :
    ∃ w, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) w m A ∧ Ep_inst_d o p w s t ∧
      ∀ i a j, Rd_entry_d i a w → KPair_d M a p j → M.mem j n := by
  let I := kp_pair_l (ZF.modelsKP z)
  let σ : Env M 5 := ⟨fun i => [t,B,o,p,s].get i,fun _ => B⟩
  let i₀ : Term 7 := .bound 1
  let a₀ : Term 7 := .newest
  let t₀ : Term 7 := .bound 2
  let B₀ : Term 7 := .bound 3
  let o₀ : Term 7 := .bound 4
  let p₀ : Term 7 := .bound 5
  let s₀ : Term 7 := .bound 6
  let φ : BinarySchema 5 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,i₀,a₀,t₀,B₀,o₀,p₀,s₀]] set[7] ⟪∃ x, ⌜rd_entry0_m⌝ₚ(⌜i₀⌝ₛ,x,⌜t₀⌝ₛ) ∧
      ((x ∈ ⌜B₀⌝ₛ ∧ ⌜kpair0_m⌝ₚ(⌜a₀⌝ₛ,⌜o₀⌝ₛ,x)) ∨
        (x ∉ ⌜B₀⌝ₛ ∧ (∃ j, ⌜rd_entry0_m⌝ₚ(j,x,⌜s₀⌝ₛ) ∧ ⌜kpair0_m⌝ₚ(⌜a₀⌝ₛ,⌜p₀⌝ₛ,j))))⟫ }
  have read i a : φ.denote σ i a ↔ ∃ x, Rd_entry_d i x t ∧
      ((M.mem x B ∧ KPair_d M a o x) ∨
        (¬M.mem x B ∧ ∃ j, Rd_entry_d j x s ∧ KPair_d M a p j)) := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,kpair0_sat_l z.1,
      rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨w,fn,edge⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ σ (source := m) (target := A) (by
    intro i hi
    obtain_dep ⟨x,_,ix⟩ := params.2.2 i hi
    by_cases hx : M.mem x B
    · obtain_dep ⟨a,code⟩ := I.total o x
      exact ⟨a,(read i a).mpr ⟨x,ix,Or.inl ⟨hx,code⟩⟩⟩
    · obtain_dep ⟨j,jx⟩ := (cover i x ix).resolve_left hx
      obtain_dep ⟨a,code⟩ := I.total p j
      exact ⟨a,(read i a).mpr ⟨x,ix,Or.inr ⟨hx,j,jx,code⟩⟩⟩) (by
    intro i _ a b ha hb
    obtain_dep ⟨x,ix,code⟩ := (read i a).mp ha
    obtain_dep ⟨y,iy,code'⟩ := (read i b).mp hb
    obtain rfl := params.1.2 i x y ix iy
    rcases code with ⟨hx,ca⟩ | ⟨hx,j,jx,ca⟩ <;> rcases code' with ⟨hx',cb⟩ | ⟨hx',l,lx,cb⟩
    · exact I.unique ca cb
    · exact (hx' hx).elim
    · exact (hx hx').elim
    · obtain rfl := tuple.2 j l x jx lx
      exact I.unique ca cb) (by
    intro i a _ ha
    obtain_dep ⟨x,_,code⟩ := (read i a).mp ha
    rcases code with ⟨hx,ca⟩ | ⟨_,j,jx,ca⟩
    · exact (alphabet.read a).mpr (Or.inl ⟨x,hx,ca⟩)
    · exact (alphabet.read a).mpr (Or.inr ⟨j,hω j (tuple.1.input_mem_of_pairMember jx),ca⟩))
  have exactSlot i a (ia : Rd_entry_d i a w) : ∃ x, Rd_entry_d i x t ∧ Ep_read_d o p s a x := by
    obtain_dep ⟨x,ix,code⟩ := (read i a).mp ((edge i a).mp ia).2
    exact ⟨x,ix,code.elim (fun h => Or.inl h.2) (fun h => Or.inr (h.2.imp fun _ h => ⟨h.2,h.1⟩))⟩
  refine ⟨w,fn,fun i x => ⟨?_,?_⟩,?_⟩
  · intro ix
    obtain_dep ⟨a,_,ia⟩ := fn.2.2 i (params.input_mem_of_pairMember ix)
    obtain_dep ⟨y,iy,ay⟩ := exactSlot i a ia
    exact ⟨a,ia,params.1.2 i y x iy ix ▸ ay⟩
  · rintro ⟨a,ia,ax⟩
    obtain_dep ⟨y,iy,ay⟩ := exactSlot i a ia
    have eq : x = y := by
      rcases ax with ax | ⟨j,aj,jx⟩ <;> rcases ay with ay | ⟨l,al,ly⟩
      · exact (kpair_injective_l M ax ay).2
      · exact (alphabet.distinct (kpair_injective_l M ax al).1).elim
      · exact (alphabet.distinct (kpair_injective_l M ay aj).1).elim
      · obtain ⟨_,rfl⟩ := kpair_injective_l M aj al
        exact tuple.1.1.2 j x y jx ly
    exact eq.symm ▸ iy
  · intro i a j ia aj
    obtain_dep ⟨x,_,ax⟩ := exactSlot i a ia
    rcases ax with ax | ⟨l,al,lx⟩
    · exact (alphabet.distinct (kpair_injective_l M ax aj).1).elim
    · exact (kpair_injective_l M aj al).2.symm ▸ tuple.1.input_mem_of_pairMember lx

variable (I : kpair_convention_l.Interpretation M) in
/-- 使用原内部弱 Skolem 取值，模板本身只有已选标签及参数槽。 -/
set_predicate Ep_eval_d / ep_eval_m (ω c X u o p l w s x) in M using I :=
  ⟪∃ t a, Formula.satisfies_isRelation_iff(t) ∧ ep_inst_sat_l(o, p, w, s, t) ∧ kpair0_sat_l(a, l, t) ∧
    wsk_choice_sat_l(ω, c, X, u, a, x)⟫


theorem Ep_eval_d.unique_l (z : M.Models ZF) {ω c X u o p l w s x y : M.Domain}
    (hx : Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s x)
    (hy : Ep_eval_d (kp_pair_l (ZF.modelsKP z)) ω c X u o p l w s y) : x = y := by
  obtain_dep ⟨t,a,ta,tt,code,vx⟩ := hx
  obtain_dep ⟨t',a',ta',tt',code',vy⟩ := hy
  have e := ta.eq_of_pairMember_iff z.1 ta' (fun i x => (tt i x).trans (tt' i x).symm)
  subst t'
  obtain rfl := kpair_unique_l M z.1 code code'
  exact wsk_choice_unique_l (kp_pair_l (ZF.modelsKP z)) vx vy

end YesMetaZFC.SetTheory.Internal
