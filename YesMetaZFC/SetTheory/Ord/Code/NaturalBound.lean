import YesMetaZFC.SetTheory.Ord.Code.Natural
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.Tactic.Witness.Let

/-! # 内部自然数配对的坐标界

典范良序中的对角点先于所有最大坐标较大的点。
内部自然数归纳据此给出两个坐标均不超过代码，供深度与前缀读取使用。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theoremₛ oc_pair_lt_of_less_l (hZF : M.Models ZF) {ω a b x y c d m n}
    (hw : M.IsOmega ω) (ha : M.mem a ω) (hb : M.mem b ω) (hx : M.mem x ω) (hy : M.mem y ω)
    (hm : M.IsOrdinalMaximum a b m) (hn : M.IsOrdinalMaximum x y n)
    (lt : M.mem m n ∨ (m = n ∧ (M.mem a x ∨ (a = x ∧ M.mem b y))))
    (left : Oc_pair_d I a b c) (right : Oc_pair_d I x y d) : M.mem c d := by
  obtain_dep ⟨_, p, hp, pc⟩ := left
  obtain_dep ⟨_, q, hq, qd⟩ := right
  have ow := hw.isOrdinal (ZF.modelsKP hZF)
  letₛ X := ⟪ω × ω⟫ using I
  obtain_dep ⟨R, hr, ho⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ow hX
  obtain_dep ⟨_, ⟨F, hf, _⟩, _⟩ := ZF.wellOrderType_existsUnique hZF I ho
  have px := (hX p).mpr ⟨a, ha, b, hb, hp⟩
  have qx := (hX q).mpr ⟨x, hx, y, hy, hq⟩
  exact (hf.relation_iff_mem hZF I ho (oc_at_function_l I hZF ow hr hf px pc)
    (oc_at_function_l I hZF ow hr hf qx qd)).mp
    ((hr.2.2 p q).mpr ⟨px, qx, a, b, x, y, m, n, hp, hq, hm, hn, lt⟩)

/-- 较小对角点的代码严格低于具有较大任一坐标的点。 -/
theoremₛ oc_pair_diagonal_lt_l (hZF : M.Models ZF) {ω i a b c d}
    (hw : M.IsOmega ω) (hi : M.mem i ω) (ha : M.mem a ω) (hb : M.mem b ω)
    (less : M.mem i a ∨ M.mem i b) (left : Oc_pair_d I i i c) (right : Oc_pair_d I a b d) :
    M.mem c d := by
  have ow := hw.isOrdinal (ZF.modelsKP hZF)
  obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem hZF.1 ow ha hb
  have om := ow.mem (hm.mem ha hb)
  have im : M.mem i m := less.elim
    (fun ia => hm.left_mem_or_eq.elim (fun am => om.transitive a am i ia) (· ▸ ia))
    (fun ib => hm.right_mem_or_eq.elim (fun bm => om.transitive b bm i ib) (· ▸ ib))
  exact oc_pair_lt_of_less_l I hZF hw hi hi ha hb (.inl ⟨rfl, .inl rfl⟩) hm (.inl im) left right

/-- 固定第二坐标时，增加第一坐标严格增加典范配对码。 -/
theoremₛ oc_pair_first_lt_l (Z : M.Models ZF) {ω a b c i j}
    (hw) (bw : M.mem b ω) (cw : M.mem c ω) (ac : M.mem a c)
    (left : Oc_pair_d I a b i) (right : Oc_pair_d I c b j) : M.mem i j := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have aw := ow.transitive c cw a ac
  obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw bw
  obtain_dep ⟨n, hn⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow cw bw
  have order : M.mem m n ∨ (m = n ∧ (M.mem a c ∨ (a = c ∧ M.mem b b))) := by
    have an : M.mem a n := hn.left_mem_or_eq.elim
      (fun cn => (ow.mem (hn.mem cw bw)).transitive c cn a ac) (· ▸ ac)
    rcases hm with ⟨e, _⟩ | ⟨e, _⟩
    · exact .inl (e.symm ▸ an)
    · exact hn.right_mem_or_eq.imp (fun h => e.symm ▸ h) (fun eq => ⟨e.trans eq, .inl ac⟩)
  exact oc_pair_lt_of_less_l I Z hw aw bw cw bw hm hn order left right

/-- 内部自然数配对的第一坐标不超过代码；归纳性质由实际公式分离。 -/
theoremₛ oc_pair_left_bound_l (hZF) {ω a b c}
    (hw ha hb) (pair : Oc_pair_d I a b c) :
    M.MemberSubset a c := by
  let kp := ZF.modelsKP hZF
  have all : ∀ x, M.mem x ω → ∀ y, M.mem y ω → ∀ z, Oc_pair_d I x y z → M.MemberSubset x z := by
    apply hw.induction
    · letₛ D := ⟪x ∈ ω | ∀ y ∈ ω, ∀ z, Oc_pair_d(x, y, z) → x ⊆ z⟫ using I
      exact ⟨D, hD⟩
    · exact fun _ he _ _ _ _ x hx => (he x hx).elim
    · intro n hn ih m sm y hy z code
      obtain_dep ⟨m', sm', hm⟩ := hw.1.2 n hn
      have hm : M.mem m ω := sm'.eq hZF.1 sm ▸ hm
      have on := hw.members_areOrdinals kp n hn
      obtain_dep ⟨d, nd⟩ := oc_pair_exists_l I hZF on on
      have sub := ih n hn d nd
      have dz := oc_pair_diagonal_lt_l I hZF hw hn hm hy (.inl sm.predecessor_mem) nd code
      have oz := (oc_pair_types_l I hZF code).2.2
      have nz := ordinal_down_l kp on oz sub dz
      intro x hx
      exact ((sm x).mp hx).elim (oz.transitive n nz x) fun eq => (hZF.1.eq_of_same_members x n eq).symm ▸ nz
  exact all a ha b hb c pair

/-- 每个低于第二坐标的自然数通过其对角点的代码严格低于配对代码。 -/
theoremₛ oc_pair_right_bound_l (hZF) ..
    (hw ha hb pair) :
    M.MemberSubset b c := by
  intro i ib
  let kp := ZF.modelsKP hZF
  have ow := hw.isOrdinal kp
  have iw := ow.transitive b hb i ib
  have oi := ow.mem iw
  obtain_dep ⟨d, diag⟩ := oc_pair_exists_l I hZF oi oi
  have dc := oc_pair_diagonal_lt_l I hZF hw iw ha hb (.inr ib) diag pair
  balance [ordinal_down_l, (oc_pair_types_l I hZF pair).2.2, oc_pair_left_bound_l]

end YesMetaZFC.SetTheory
