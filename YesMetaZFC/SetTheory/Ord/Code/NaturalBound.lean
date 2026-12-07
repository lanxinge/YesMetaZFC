import YesMetaZFC.SetTheory.Ord.Code.Natural
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 内部自然数配对的坐标界

典范良序中的对角点先于所有最大坐标较大的点。
内部自然数归纳据此给出两个坐标均不超过代码，供深度与前缀读取使用。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 较小对角点的代码严格低于具有较大任一坐标的点。 -/
theorem oc_pair_diagonal_lt_l (hZF : M.Models ZF) {ω i a b c d : M.Domain}
    (hw : M.IsOmega ω) (hi : M.mem i ω) (ha : M.mem a ω) (hb : M.mem b ω)
    (less : M.mem i a ∨ M.mem i b) (left : Oc_pair_d I i i c) (right : Oc_pair_d I a b d) :
    M.mem c d := by
  obtain_dep ⟨s,p,hp,pc⟩ := left
  obtain_dep ⟨t,q,hq,qd⟩ := right
  have ow := hw.isOrdinal (ZF.modelsKP hZF)
  obtain ⟨X,hX⟩ := ZF.exists_cartesianProduct hZF I ω ω
  obtain_dep ⟨R,hr,ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ow hX
  obtain_dep ⟨_,⟨F,hf,_⟩,_⟩ := ZF.wellOrderType_existsUnique hZF I ho
  have px := (hX p).mpr ⟨i,hi,i,hi,hp⟩
  have qx := (hX q).mpr ⟨a,ha,b,hb,hq⟩
  have fp := oc_at_function_l I hZF ow hr hf px pc
  have fq := oc_at_function_l I hZF ow hr hf qx qd
  obtain ⟨m,hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem hZF.1 ow ha hb
  have om := ow.mem (hm.mem ha hb)
  have im : M.mem i m := less.elim
    (fun ia => hm.left_mem_or_eq.elim (fun am => om.transitive a am i ia) (fun eq => eq ▸ ia))
    (fun ib => hm.right_mem_or_eq.elim (fun bm => om.transitive b bm i ib) (fun eq => eq ▸ ib))
  exact (hf.relation_iff_mem hZF I ho fp fq).mp
    ((hr.2.2 p q).mpr ⟨px,qx,i,i,a,b,i,m,hp,hq,Or.inl ⟨rfl,Or.inl rfl⟩,hm,Or.inl im⟩)

/-- 固定第二坐标时，增加第一坐标严格增加典范配对码。 -/
theorem oc_pair_first_lt_l (Z : M.Models ZF) {ω a b c i j : M.Domain}
    (hw : M.IsOmega ω) (bw : M.mem b ω) (cw : M.mem c ω) (ac : M.mem a c)
    (left : Oc_pair_d I a b i) (right : Oc_pair_d I c b j) : M.mem i j := by
  obtain_dep ⟨s,p,hp,pi⟩ := left
  obtain_dep ⟨t,q,hq,qj⟩ := right
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have aw := ow.transitive c cw a ac
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨R,rel,wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z I ow prod
  obtain_dep ⟨δ,⟨F,fn,_⟩,_⟩ := ZF.wellOrderType_existsUnique Z I wo
  have pX := (prod p).mpr ⟨a,aw,b,bw,hp⟩
  have qX := (prod q).mpr ⟨c,cw,b,bw,hq⟩
  obtain ⟨m,hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw bw
  obtain ⟨n,hn⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow cw bw
  have order : M.mem m n ∨ (m = n ∧ (M.mem a c ∨ (a = c ∧ M.mem b b))) := by
    have an : M.mem a n := hn.left_mem_or_eq.elim
      (fun cn => (ow.mem (hn.mem cw bw)).transitive c cn a ac) (fun eq => eq ▸ ac)
    rcases hm with ⟨e,_⟩ | ⟨e,_⟩
    · exact Or.inl (e.symm ▸ an)
    · exact hn.right_mem_or_eq.imp (fun h => e.symm ▸ h) (fun eq => ⟨e.trans eq,Or.inl ac⟩)
  exact (fn.relation_iff_mem Z I wo (oc_at_function_l I Z ow rel fn pX pi)
    (oc_at_function_l I Z ow rel fn qX qj)).mp
    ((rel.2.2 p q).mpr ⟨pX,qX,a,b,c,b,m,n,hp,hq,hm,hn,order⟩)

/-- 内部自然数配对的第一坐标不超过代码；归纳性质由实际公式分离。 -/
theorem oc_pair_left_bound_l (hZF : M.Models ZF) {ω a b c : M.Domain}
    (hw : M.IsOmega ω) (ha : M.mem a ω) (hb : M.mem b ω) (pair : Oc_pair_d I a b c) :
    M.MemberSubset a c := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let φ : UnarySchema 1 := { code := closedₛ set[2] ⟪∀ b ∈ ⌜(.bound 1 : Term 2)⌝ₛ, ∀ c,
    ⌜(oc_pair_m (𝒞 := 𝒞))⌝ₚ(⌜(Term.newest : Term 2)⌝ₛ,b,c) →
      ⌜Formula.subset⌝ₚ(⌜(Term.newest : Term 2)⌝ₛ,c)⟫ }
  have sat x : φ.denote ρ x ↔ ∀ y, M.mem y ω → ∀ z, Oc_pair_d I x y z → M.MemberSubset x z := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff,oc_pair_sat_l I hZF.1,Formula.satisfies_subset_iff,
      Definitional.Term.eval_weaken]
    rfl
  have all : ∀ x, M.mem x ω → φ.denote ρ x := by
    apply hw.induction _ (ZF.separation_exists_d hZF φ ρ ω)
    · intro e he
      exact (sat e).mpr (fun _ _ _ _ x hx => (he x hx).elim)
    · intro n hn ih m sm
      apply (sat m).mpr
      intro y hy z code
      obtain_dep ⟨m',sm',hm⟩ := hw.1.2 n hn
      have hm : M.mem m ω := sm'.eq hZF.1 sm ▸ hm
      have on := hw.members_areOrdinals (ZF.modelsKP hZF) n hn
      obtain ⟨d,nd⟩ := oc_pair_exists_l I hZF on on
      have sub := (sat n).mp ih n hn d nd
      have dz := oc_pair_diagonal_lt_l I hZF hw hn hm hy (.inl sm.predecessor_mem) nd code
      have oz := (oc_pair_types_l I hZF code).2.2
      have nz := ordinal_down_l (ZF.modelsKP hZF) on oz sub dz
      intro x hx
      rcases (sm x).mp hx with hx | eq
      · exact oz.transitive n nz x hx
      · exact (hZF.1.eq_of_same_members x n eq).symm ▸ nz
  exact (sat a).mp (all a ha) b hb c pair

/-- 每个低于第二坐标的自然数通过其对角点的代码严格低于配对代码。 -/
theorem oc_pair_right_bound_l (hZF : M.Models ZF) {ω a b c : M.Domain}
    (hw : M.IsOmega ω) (ha : M.mem a ω) (hb : M.mem b ω) (pair : Oc_pair_d I a b c) :
    M.MemberSubset b c := by
  intro i ib
  let kp := ZF.modelsKP hZF
  have ow := hw.isOrdinal kp
  have iw := ow.transitive b hb i ib
  have oi := ow.mem iw
  obtain ⟨d,diag⟩ := oc_pair_exists_l I hZF oi oi
  have dc := oc_pair_diagonal_lt_l I hZF hw iw ha hb (.inr ib) diag pair
  exact ordinal_down_l kp oi (oc_pair_types_l I hZF pair).2.2 (oc_pair_left_bound_l I hZF hw iw iw diag) dc

end YesMetaZFC.SetTheory
