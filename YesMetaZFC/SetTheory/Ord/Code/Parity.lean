import YesMetaZFC.SetTheory.Ord.Arithmetic.Noncommutative
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut.Numeral
import YesMetaZFC.Tactic.Witness.Let

/-! # 限序数内的奇偶标记

偶标记为左乘二，奇标记再取一个后继。只沿共同极限起点以后的有限尾段
构造证书，因此整个配对保持在原限序数内。 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Oc_double_d / oc_double_m (U n l F G a b) in M using k, k.1 :=
  ⟪KP.succ0_sat_l(l,n) ∧ fn0_sat_l(l,U,F) ∧ fn0_sat_l(l,U,G) ∧ rd_entry0_sat_l(n,a,F) ∧ rd_entry0_sat_l(n,b,G) ∧
    (∃ z ∈ l, ∃ c ∈ U, num0_sat_l[0] (z) ∧ (num0_sat_l[0] (c) ∨ KP.limit0_sat_l(c)) ∧
      rd_entry0_sat_l(z,c,F) ∧ rd_entry0_sat_l(z,c,G)) ∧
    (∀ i ∈ n, ∃ j ∈ l, KP.succ0_sat_l(j,i) ∧ ∃ x ∈ U, ∃ y ∈ U, ∃ p ∈ U, ∃ q ∈ U, ∃ s ∈ U,
      rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧ rd_entry0_sat_l(i,p,G) ∧ rd_entry0_sat_l(j,s,G) ∧
      KP.succ0_sat_l(y,x) ∧ KP.succ0_sat_l(q,p) ∧ KP.succ0_sat_l(s,q))⟫

theoremₛ oc_double_delta_l {d} (U n l F G a b : Term d) : (oc_double_m U n l F G a b).IsDelta0 :=
  .conj (KP.succ0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <|
  .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj
    (.existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (.conj (.disj (num0_delta_l ..) (KP.limit0_delta_l _))
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))
    (.forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <|
      .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
      .conj (rd_entry0_delta_l ..) (.conj (KP.succ0_delta_l ..) (.conj (KP.succ0_delta_l ..) (KP.succ0_delta_l ..))))

theoremₛ Oc_double_d.retarget_l {U V n l F G a b} (tv : M.TransitiveSet V)
    (h : Oc_double_d U n l F G a b) (f : ∀ i x, Rd_entry_d i x F → M.mem x V)
    (g : ∀ i x, Rd_entry_d i x G → M.mem x V) : Oc_double_d V n l F G a b := by
  obtain_dep ⟨nl, ff, fg, na, nb, ⟨z, zl, c, _, zz, base, zc, zc'⟩, step⟩ := h
  refine ⟨nl, ff.retarget_l f, fg.retarget_l g, na, nb, ⟨z, zl, c, f z c zc, zz, base, zc, zc'⟩, fun i hi => ?_⟩
  obtain_dep ⟨j, jl, ij, x, _, y, _, p, _, q, _, s, _, ix, jy, ip, js, xy, pq, qs⟩ := step i hi
  exact ⟨j, jl, ij, x, f i x ix, y, f j y jy, p, g i p ip, q, tv s (g j s js) q qs.predecessor_mem,
    s, g j s js, ix, jy, ip, js, xy, pq, qs⟩

variable (k : M.Models KP) in
private set_predicate Oc_double_exists_d / oc_double_exists_m (U ω a) in M using k :=
  ⟪∃ n ∈ ω, ∃ l F G b, Oc_double_d(U,n,l,F,G,a,b)⟫

theoremₛ oc_succ_in_lim_l (k : M.Models KP) {a s U} (lim : M.IsLimitOrdinal U) (aU : M.mem a U)
    (as : M.SuccessorOf s a) : M.mem s U := by
  obtain_dep ⟨s', s'U, as'⟩ := lim.2.2 a aU
  exact ordinal_down_l k (KP.successor_isOrdinal k (lim.1.mem aU) as) lim.1
    (fun x hx => ((as x).mp hx).elim ((lim.1.mem s'U).transitive a as' x)
      (fun eq => (k.1.eq_of_same_members x a eq).symm ▸ as')) s'U

/-- 从限序数内任一输入构造有限标记历史，历史中的序数都在同一限序数内。 -/
theoremₛ oc_double_exists_l (Z : M.Models ZF) {ω U a} (hw : M.IsOmega ω)
    (lim aU) : ∃ n, M.mem n ω ∧ ∃ l F G b, Oc_double_d U n l F G a b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  letₛ E := ⟪x ∈ a | ¬ Oc_double_exists_d(U, ω, x)⟫
  apply (lim.1.mem aU).inductionWithin (Oc_double_exists_d U ω) ⟨E, hE⟩
  intro x ox xa ih
  have xU := xa.elim (fun eq => eq.symm ▸ aU) (lim.1.transitive a aU x)
  obtain_dep ⟨z, ez, zw⟩ := hw.1.1
  have base (e : Num_d 0 x ∨ M.IsLimitOrdinal x) : Oc_double_exists_d U ω x := by
    obtain_dep ⟨l, zl, _⟩ := hw.1.2 z zw
    letₛ F := ⟪l ↦ x ∈ U⟫ using I via xU with hF, code
    have za := (code z x).mpr ⟨zl.predecessor_mem, rfl⟩
    exact ⟨z, zw, l, F, F, x, zl, fn0_of_function_l k hF, fn0_of_function_l k hF, za, za,
      ⟨z, zl.predecessor_mem, x, xU, ez, e, za, za⟩, fun i iz => (ez i iz).elim⟩
  rcases ox.classify k.1 with e | ⟨c, _, ca⟩ | e
  · exact base (.inl e)
  · obtain_dep ⟨n, nw, l, F, G, b, nl, ff, fg, nc, nb, start, step⟩ := ih c ca.predecessor_mem
    obtain_dep ⟨l', nl', l'w⟩ := hw.1.2 n nw
    have eq := Structure.SuccessorOf.eq Z.1 nl' nl
    subst l'
    have bU := (fg.bound_l nb).2
    letₛ q := ⟪succₛ((succₛ(b) as p))⟫
    have pU := oc_succ_in_lim_l k lim bU hp
    have qU := oc_succ_in_lim_l k lim pU hq
    obtain_dep ⟨s, ls, _⟩ := hw.1.2 l l'w
    obtain_dep ⟨F', ff', rf⟩ := Combinatorics.tr_append_l I k (ow.mem l'w) ls (fn0_function_l k ff) xU
    obtain_dep ⟨G', fg', rg⟩ := Combinatorics.tr_append_l I k (ow.mem l'w) ls (fn0_function_l k fg) qU
    have af := (rf l x).mpr (.inr ⟨rfl, rfl⟩)
    have qg := (rg l q).mpr (.inr ⟨rfl, rfl⟩)
    obtain_dep ⟨e, el, v, vU, ee, bv, ev, ev'⟩ := start
    refine ⟨l, l'w, s, F', G', q, ls, fn0_of_function_l k ff', fn0_of_function_l k fg', af, qg,
      ⟨e, (ls e).mpr (.inl el), v, vU, ee, bv, (rf e v).mpr (.inl ev), (rg e v).mpr (.inl ev')⟩, fun i il => ?_⟩
    rcases (nl i).mp il with in' | ei
    · obtain_dep ⟨j, jl, ij, x, xU, y, yU, u, uU, v, vU, w, wU, ix, jy, iu, jw, xy, uv, vw⟩ := step i in'
      exact ⟨j, (ls j).mpr (.inl jl), ij, x, xU, y, yU, u, uU, v, vU, w, wU,
        (rf i x).mpr (.inl ix), (rf j y).mpr (.inl jy), (rg i u).mpr (.inl iu), (rg j w).mpr (.inl jw), xy, uv, vw⟩
    · have e := Z.1.eq_of_same_members i n ei
      subst i
      exact ⟨l, ls.predecessor_mem, nl, c, lim.1.transitive x xU c ca.predecessor_mem, x, xU, b, bU, p, pU, q, qU,
        (rf n c).mpr (.inl nc), af, (rg n b).mpr (.inl nb), qg, ca, hp, hq⟩
  · exact base (.inr e)

private theoremₛ oc_two_limit_l (Z) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω two a : M.Domain} (hw) (ht : M.IsOrdinalTwo two) (lim : M.IsLimitOrdinal a) :
    M.IsOrdinalMultiplication I a two a := by
  let k := ZF.modelsKP Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  obtain_dep ⟨β, n, ⟨oβ, nw, b, mul, add⟩, _⟩ := ZF.ordinalDivision_existsUnique_pair Z I lim.1 ow ⟨e, ew⟩
  have ne x (xn : M.mem x n) : False := by
    obtain_dep ⟨j, jw, s⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw ⟨x, xn⟩
    obtain_dep ⟨c, _, ca⟩ := (ZF.ordinalAddition_successor_iff Z I (ow.mem jw) s).mp add
    obtain_dep ⟨d, da, cd⟩ := lim.2.2 c ca.predecessor_mem
    exact KP.mem_irrefl_d k c (((ca d).mp da).elim
      ((lim.1.mem ca.predecessor_mem).transitive d · c cd) (Z.1.eq_of_same_members d c · ▸ cd))
  have eq := (ZF.ordinalAddition_zero_iff Z I ne).mp add
  subst b
  obtain_dep ⟨x, tx, _⟩ := ZF.ordinalMultiplication_existsUnique Z I two ow
  have eq := ZF.ordinalMultiplication_two_omega Z I hw ht tx
  subst x
  obtain_dep ⟨y, ty, _⟩ := ZF.ordinalMultiplication_existsUnique Z I two lim.1
  exact (ZF.ordinalMultiplication_assoc Z I (ht.isOrdinal k) ow oβ tx mul ty mul) ▸ ty

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (e : Extensional M) in
private set_predicate Oc_double_at_d / oc_double_at_m (U l F G two i) in M using I, e :=
  ⟪i ∈ l → ∀ x ∈ U, ∀ y ∈ U, rd_entry0_sat_l(i,x,F) → rd_entry0_sat_l(i,y,G) →
    Formula.satisfies_isOrdinalMultiplication_iff(y,two,x)⟫

/-- 任意通过有限尾段核验的两列，端点满足原序数乘法。 -/
theoremₛ Oc_double_d.value_l (Z) {ω U n l F G a b two}
    (hw) (nw : M.mem n ω) (ht h) (ord : ∀ i x, Rd_entry_d i x F → M.IsOrdinal x) :
    M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) b two a := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  obtain_dep ⟨nl, ff, fg, na, nb, ⟨z, _, c, _, zz, base, zc, zc'⟩, step⟩ := h
  have all : ∀ i, M.mem i ω → Oc_double_at_d I U l F G two i := by
    apply hw.induction
    · letₛ D := ⟪i ∈ ω | Oc_double_at_d(U, l, F, G, two, i)⟫ using I
      exact ⟨D, hD⟩
    · intro e ee _ x _ y _ zx zy
      have eq : e = z := Z.1.eq_of_same_members e z fun x => iff_of_false (ee x) (zz x)
      subst e
      have ex := (fn0_function_l k ff).1.2 z x c zx zc
      have ey := (fn0_function_l k fg).1.2 z y c zy zc'
      subst x y
      exact base.elim (fun cz => (ZF.ordinalMultiplication_zero_iff Z I (ht.isOrdinal k) cz).mpr cz)
        (oc_two_limit_l Z I hw ht)
    · intro i _ ih j ij jl x _ y _ jx jy
      have in' : M.mem i n := ((nl j).mp jl).elim (fun jn => (ow.mem nw).transitive j jn i ij.predecessor_mem)
        (fun e => Z.1.eq_of_same_members j n e ▸ ij.predecessor_mem)
      obtain_dep ⟨j', _, ij', a, aU, b, _, p, pU, q, _, s, _, ia, jb, ip, js, ab, pq, qs⟩ := step i in'
      have ej := Structure.SuccessorOf.eq Z.1 ij' ij
      subst j'
      have ex := (fn0_function_l k ff).1.2 j x b jx jb
      have ey := (fn0_function_l k fg).1.2 j y s jy js
      subst x y
      exact (ZF.ordinalMultiplication_successor_iff Z I (ht.isOrdinal k) (ord i a ia) ab).mpr
        ⟨p, ih ((nl i).mpr (.inl in')) a aU p pU ia ip, (ZF.ordinalAddition_two_iff Z I ht).mpr ⟨q, pq, qs⟩⟩
  exact all n nw nl.predecessor_mem a (ff.bound_l na).2 b (fg.bound_l nb).2 na nb

variable (e : Extensional M) in
private set_predicate Oc_two_d / oc_two_m (t) in M using e :=
  ⟪num0_sat_l[2] (t)⟫

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (k : M.Models KP) (o : Nat) in
set_predicate Oc_tag_d / oc_tag_m (a b) in M using I, k, k.1, o :=
  ⟪KP.ord0_sat_l(a) ∧ ∃ t e x, Oc_two_d(t) ∧ num0_sat_l(e) ∧ e ∈ t ∧
    Formula.satisfies_isOrdinalMultiplication_iff(x,t,a) ∧ Formula.satisfies_isOrdinalAddition_iff(b,x,e)⟫

theoremₛ Oc_tag_d.injective_l (Z) .. (I)
    {i j} {a b c} (h : Oc_tag_d I i a c) (g : Oc_tag_d I j b c) : i = j ∧ a = b := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨oa, t, e, x, nt, ne, et, tx, xc⟩ := h
  obtain_dep ⟨ob, t', f, y, nt', nf, ft, ty, yc⟩ := g
  have eq := num_unique_l Z.1 nt' nt
  subst t'
  have ht : M.IsOrdinalTwo t := nt
  obtain_dep ⟨ab, ef⟩ := ZF.ordinalMultiplication_block_coordinates_unique Z I (ht.isOrdinal k) ⟨e, et⟩ oa ob tx ty et ft xc yc
  exact ⟨num_injective_l k ne (ef.symm ▸ nf), ab⟩

theoremₛ Oc_tag_d.value_unique_l (Z) .. (I)
    {i} {a b c} (h : Oc_tag_d I i a b) (g : Oc_tag_d I i a c) : b = c := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨oa, t, e, x, nt, ne, et, tx, xb⟩ := h
  obtain_dep ⟨_, t', f, y, nt', nf, _, ty, yc⟩ := g
  have eq := num_unique_l Z.1 nt' nt
  subst t'
  have eq := num_unique_l Z.1 nf ne
  subst f
  obtain_dep ⟨z, _, uniq⟩ := ZF.ordinalMultiplication_existsUnique Z I t oa
  have eq := (uniq y ty).trans (uniq x tx).symm
  subst y
  have ht : M.IsOrdinalTwo t := nt
  obtain_dep ⟨z, _, uniq⟩ := ZF.ordinalAddition_existsUnique Z I x ((ht.isOrdinal k).mem et)
  exact (uniq b xb).trans (uniq c yc).symm

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (Z : M.Models ZF)
    {ω a b γ : M.Domain}
include Z

/-- 奇数标记总有定义。 -/
theoremₛ oc_odd_l (oa : M.IsOrdinal a) : ∃ b, Oc_tag_d I 1 a b := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨t, e, ne, et⟩ := num_exists_l k 2
  obtain_dep ⟨x,tx,_⟩ := ZF.ordinalMultiplication_existsUnique Z I t oa
  obtain_dep ⟨b,xb,_⟩ := ZF.ordinalAddition_existsUnique Z I x (KP.ordinalOne_isOrdinal k ne)
  exact ⟨b,oa,t,e,x,⟨e,ne,et⟩,ne,et.predecessor_mem,tx,xb⟩

theoremₛ Oc_tag_d.lt_l (tag : Oc_tag_d I 1 a b) : M.mem a b := by
  obtain_dep ⟨oa,t,e,x,nt,ne,et,tx,xb⟩ := tag
  have ht : M.IsOrdinalTwo t := nt
  have step := (ZF.ordinalAddition_one_iff Z I ne).mp xb
  exact (ZF.ordinalMultiplication_right_eq_or_mem Z I (ht.isOrdinal (ZF.modelsKP Z)) ⟨e,et⟩ oa tx).elim
    (fun eq => eq.symm ▸ step.predecessor_mem) (fun ax => (step a).mpr (.inl ax))

/-- 左乘二再加标记不越过任何原来在上方的极限序数。 -/
theoremₛ Oc_tag_d.below_l {i} (tag : Oc_tag_d I i a b)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal γ) (ag : M.mem a γ) : M.mem b γ := by
  obtain_dep ⟨_,t,e,x,nt,_,et,tx,xb⟩ := tag
  have ht : M.IsOrdinalTwo t := nt
  exact (ZF.ordinalMultiplication_mem_iff Z I (ht.isOrdinal (ZF.modelsKP Z)) lim.1
    (oc_two_limit_l Z I hw ht lim)).mpr ⟨a,ag,x,tx,e,et,xb⟩

end

variable (k : M.Models KP) (o : Bool) in
set_predicate Oc_tag0_d / oc_tag0_m (U a b) in M using k, k.1, o :=
  ⟪∃ n ∈ U, ∃ l ∈ U, ∃ F ∈ U, ∃ G ∈ U, ∃ c ∈ U,
    KP.n0_sat_l(n) ∧ Oc_double_d(U,n,l,F,G,a,c) ∧
    (∀ i ∈ l, ∀ x ∈ U, rd_entry0_sat_l(i,x,F) → KP.ord0_sat_l(x)) ∧
    (if o then KP.succ0_sat_l(b,c) else Formula.satisfies_extensionalEq_iff_eq(b,c))⟫

theoremₛ oc_tag0_delta_l (o : Bool) .. (U a b) : (oc_tag0_m o U a b).IsDelta0 := by
  cases o <;> unfold oc_tag0_m <;> repeat apply Formula.IsDelta0.existsMem
  · exact .conj (KP.n0_delta_l _) (.conj (oc_double_delta_l ..)
      (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (KP.ord0_delta_l _)))) (.atom ..)))
  · exact .conj (KP.n0_delta_l _) (.conj (oc_double_delta_l ..)
      (.conj (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (KP.ord0_delta_l _)))) (KP.succ0_delta_l ..)))

theoremₛ Oc_tag0_d.mono_l {o} {U V a b} (h : Oc_tag0_d o U a b) (tv)
    (uv : M.MemberSubset U V) : Oc_tag0_d o V a b := by
  obtain_dep ⟨n, nU, l, lU, F, fU, G, gU, c, cU, nat, run, ord, fin⟩ := h
  exact ⟨n, uv _ nU, l, uv _ lU, F, uv _ fU, G, uv _ gU, c, uv _ cU, nat,
    run.retarget_l tv (fun _ _ h => uv _ (run.2.1.bound_l h).2) (fun _ _ h => uv _ (run.2.2.1.bound_l h).2),
    fun i il x _ ix => ord i il x (run.2.1.bound_l ix).2 ix, fin⟩

/-- 低层证书读回同一个全局标记。 -/
theoremₛ Oc_tag0_d.tag_l (Z) {ω U a b} (hw) {o}
    (h) : Oc_tag_d (kp_pair_l (ZF.modelsKP Z)) (if o then 1 else 0) a b := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨x, hx, nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain_dep ⟨n, _, l, _, F, _, G, _, c, _, nn, run, ord, fin⟩ := h
  have nw := hx.eq_l Z.1 hw ▸ (nat n).mpr nn
  have oa {i a} (ia : Rd_entry_d i a F) := ord i (run.2.1.bound_l ia).1 a (run.2.1.bound_l ia).2 ia
  obtain_dep ⟨t, nt⟩ := num_exists_l k 2
  have value := run.value_l Z hw nw (show M.IsOrdinalTwo t from nt) (fun _ _ => oa)
  have aord := oa run.2.2.2.1
  obtain_dep ⟨one, ⟨z, nz, sz⟩, st⟩ := nt
  have zo := (KP.successor_isOrdinal k (KP.ordinalOne_isOrdinal k ⟨z, nz, sz⟩) st).transitive
    one st.predecessor_mem z sz.predecessor_mem
  cases o
  · change b = c at fin
    subst b
    exact ⟨aord, t, z, c, ⟨one, ⟨z, nz, sz⟩, st⟩, nz, zo, value, (ZF.ordinalAddition_zero_iff Z I nz).mpr rfl⟩
  · change M.SuccessorOf b c at fin
    exact ⟨aord, t, one, c, ⟨one, ⟨z, nz, sz⟩, st⟩, ⟨z, nz, sz⟩, st.predecessor_mem, value,
      (ZF.ordinalAddition_one_iff Z I ⟨z, nz, sz⟩).mpr fin⟩

end YesMetaZFC.SetTheory
