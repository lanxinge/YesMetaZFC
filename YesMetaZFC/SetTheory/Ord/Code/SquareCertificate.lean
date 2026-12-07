import YesMetaZFC.SetTheory.Ord.Code.Pair
import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.KP.OrdinalCore

section _merged_0_BoundedOrder
/-! # 规范序数方块及其比较的有界检查

方块用双向有界配对覆盖刻画。比较的六个坐标全部界于原方块边长；
最大值是原坐标之一，因此这些界不删掉任何合法比较。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Oc_grid_d / oc_grid_m (t X) in M :=
  ⟪(∀ p ∈ X, ∃ a ∈ t, ∃ b ∈ t, kpair0_sat_l(p, a, b)) ∧
    (∀ a ∈ t, ∀ b ∈ t, ∃ p ∈ X, kpair0_sat_l(p, a, b))⟫

theorem oc_grid_delta_l {d} (t X : Term d) : Formula.IsDelta0 (oc_grid_m t X) :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))

theorem oc_grid_read_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {t X : M.Domain} :
    Oc_grid_d t X ↔ M.IsCartesianProduct (kpair_interpretation_l M hE hP) X t t := by
  constructor
  · intro h p
    exact ⟨h.1 p,fun ⟨a,ha,b,hb,pair⟩ => by
      obtain_dep ⟨q,hq,code⟩ := h.2 a ha b hb
      exact (kpair_unique_l M hE code pair) ▸ hq⟩
  · intro h
    refine ⟨fun p hp => (h p).mp hp,fun a ha b hb => ?_⟩
    obtain_dep ⟨p,pair⟩ := (kpair_interpretation_l M hE hP).total a b
    exact ⟨p,(h p).mpr ⟨a,ha,b,hb,pair⟩,pair⟩

set_predicate Oc_less_d / oc_less_m (t p q) in M :=
  ⟪∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ d ∈ t, ∃ m ∈ t, ∃ n ∈ t,
    kpair0_sat_l(p, a, b) ∧ kpair0_sat_l(q, c, d) ∧
    Formula.satisfies_isOrdinalMaximum_iff(a, b, m) ∧ Formula.satisfies_isOrdinalMaximum_iff(c, d, n) ∧
    (m ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(m, n) ∧ (a ∈ c ∨ Formula.satisfies_extensionalEq_iff_eq(a, c) ∧ b ∈ d))⟫

theorem oc_less_delta_l {d} (t p q : Term d) : Formula.IsDelta0 (oc_less_m t p q) := by
  have max {n} (a b m : Term n) : (Formula.isOrdinalMaximum a b m).IsDelta0 :=
    .disj (.conj (.atom _ _ _) (.disj (.atom _ _ _) (.mem _ _))) (.conj (.atom _ _ _) (.mem _ _))
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (.conj (max ..) (.conj (max ..)
      (.disj (.mem _ _) (.conj (.atom _ _ _) (.disj (.mem _ _) (.conj (.atom _ _ _) (.mem _ _))))))))))))))

theorem oc_less_read_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {t X p q : M.Domain}
    (grid : Oc_grid_d t X) (hp : M.mem p X) (hq : M.mem q X) :
    Oc_less_d t p q ↔ M.CanonicalOrdinalPairLess (kpair_interpretation_l M hE hP) p q := by
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,m,_,n,_,pa,qb,am,bn,lt⟩
    exact_pack ⟨a,b,c,d,m,n,pa,qb,am,bn,lt⟩
  · rintro ⟨a,b,c,d,m,n,pa,qb,am,bn,lt⟩
    obtain_dep ⟨a',ha,b',hb,pa'⟩ := grid.1 p hp
    obtain_dep ⟨c',hc,d',hd,qb'⟩ := grid.1 q hq
    obtain_dep ⟨ea,eb⟩ := kpair_injective_l M pa' pa
    obtain_dep ⟨ec,ed⟩ := kpair_injective_l M qb' qb
    subst a' b' c' d'
    exact_pack ⟨a,ha,b,hb,c,hc,d,hd,m,am.mem ha hb,n,bn.mem hc hd,pa,qb,am,bn,lt⟩

end YesMetaZFC.SetTheory
end _merged_0_BoundedOrder

section _merged_1_SquareCertificate
/-! # 规范代码方块的实际 Δ₀ 坍塌证书

有界矩阵检查完整方块、满射函数和次序保持。向背景读回后，原典范
良序及坍塌方程由这些检查恢复，因此每个图值都是原 Oc_pair_d 代码。
值域为一个序数，故同一张图完整覆盖任何已登记代码的全部前驱。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

section
variable (hKP : M.Models KP)

set_predicate Oc_square_d / oc_square_m (t X η F) in M using hKP, hKP.1 :=
  ⟪KP.ord0_sat_l(t) ∧ Oc_grid_d(t, X) ∧ KP.ord0_sat_l(η) ∧
    fn0_sat_l(X, η, F) ∧
    (∀ d ∈ η, ∃ p ∈ X, rd_entry0_sat_l(p, d, F)) ∧
    (∀ p ∈ X, ∀ q ∈ X, ∀ d ∈ η, ∀ e ∈ η,
    rd_entry0_sat_l(p, d, F) → rd_entry0_sat_l(q, e, F) →
    (Oc_less_d(t, p, q) ↔ d ∈ e))⟫

end

theorem oc_square_delta_l {d} (t X η F : Term d) : Formula.IsDelta0 (oc_square_m t X η F) :=
  .conj (KP.ord0_delta_l _) (.conj (oc_grid_delta_l ..) (.conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (oc_less_delta_l ..) (.mem _ _))))))))))))

include hZF

/-- 有界次序同构恢复原良序坍塌的每个成员方程。 -/
theorem Oc_square_d.collapse_l {t X η F : M.Domain} (cert : Oc_square_d t X η F) :
    ∃ R, M.IsCanonicalOrdinalPairOrder I R X t ∧ M.IsWellOrderCollapseFunction I F R X X ∧ M.IsRangeOf I η F := by
  obtain_dep ⟨ordinal,grid,rangeOrdinal,fn,onto,compare⟩ := cert
  have product := (oc_grid_read_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).mp grid
  obtain_dep ⟨R,order,_⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ordinal product
  have ff := fn0_function_l (ZF.modelsKP hZF) fn
  refine ⟨R,order,⟨ff.1,ff.2.1,⟨fun _ h => h,fun _ _ _ h _ => h⟩,?_⟩,?_⟩
  · intro p hp d pd e
    have hd := (fn.bound_l pd).2
    constructor
    · intro ed
      have he := rangeOrdinal.transitive d hd e ed
      obtain_dep ⟨q,hq,qe⟩ := onto e he
      exact ⟨q,hq,(order.2.2 q p).mpr ⟨hq,hp,
        (oc_less_read_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) grid hq hp).mp
          ((compare q hq p hp e he d hd qe pd).mpr ed)⟩,qe⟩
    · rintro ⟨q,hq,qp,qe⟩
      exact (compare q hq p hp e (fn.bound_l qe).2 d hd qe pd).mp
        ((oc_less_read_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) grid hq hp).mpr ((order.2.2 q p).mp qp).2.2)
  · intro d
    exact ⟨fun hd => (onto d hd).elim fun p h => ⟨p,h.2⟩,fun ⟨p,pd⟩ => (fn.bound_l pd).2⟩

theorem oc_square_exists_l {t X : M.Domain} (ordinal : M.IsOrdinal t) (product : M.IsCartesianProduct I X t t) :
    ∃ η F, Oc_square_d t X η F := by
  obtain_dep ⟨R,order,well⟩ := ZF.exists_canonicalOrdinalPairWellOrder hZF I ordinal product
  obtain_dep ⟨η,⟨F,collapse,range⟩,_⟩ := ZF.wellOrderType_existsUnique hZF I well
  have grid := (oc_grid_read_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).mpr product
  have target : M.IsOrdinal η := Structure.IsWellOrderType.isOrdinal hZF I well ⟨F,collapse,range⟩
  have fn : M.IsSetFunctionFromTo I F X η := ⟨collapse.1,collapse.2.1,fun p hp => by
    obtain_dep ⟨d,pd⟩ := (collapse.2.1 p).mp hp
    exact ⟨d,(range d).mpr ⟨p,pd⟩,pd⟩⟩
  refine_pack ⟨η,F,ordinal,grid,target,fn0_of_function_l (ZF.modelsKP hZF) fn,?_,?_⟩
  · intro d hd
    obtain_dep ⟨p,pd⟩ := (range d).mp hd
    exact ⟨p,fn.input_mem_of_pairMember pd,pd⟩
  · intro p hp q hq d _ e _ pd qe
    have edges : M.PairMember I p q R ↔ M.CanonicalOrdinalPairLess I p q :=
      (order.2.2 p q).trans ⟨fun h => h.2.2,fun h => ⟨hp,hq,h⟩⟩
    exact (oc_less_read_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) grid hp hq).trans
      (edges.symm.trans (collapse.relation_iff_mem hZF I well pd qe))

/-- 原代码选择一个实际完整方块图，原配对对象和代码值均保持。 -/
theorem oc_pair_square_l {a b c : M.Domain} (code : Oc_pair_d I a b c) :
    ∃ t X η F p, Oc_square_d t X η F ∧ KPair_d M p a b ∧ M.mem p X ∧ Rd_entry_d p c F := by
  obtain_dep ⟨t,p,pair,ordinal,X,R,order,hp,value⟩ := code
  obtain_dep ⟨η,F,cert⟩ := oc_square_exists_l hZF ordinal order.1
  obtain_dep ⟨R',order',collapse,_⟩ := cert.collapse_l hZF
  exact_pack ⟨t,X,η,F,p,cert,pair,hp,oc_at_function_l I hZF ordinal order' collapse hp ⟨ordinal,X,R,order,hp,value⟩⟩

/-- 图覆盖值域内每个全局规范代码；因值域传递，特别覆盖当前代码的全部前驱。 -/
theorem Oc_square_d.codes_l {t X η F : M.Domain} (cert : Oc_square_d t X η F) (a b c : M.Domain) :
    Oc_pair_d I a b c ∧ M.mem c η ↔ ∃ p, M.mem p X ∧ KPair_d M p a b ∧ Rd_entry_d p c F := by
  obtain_dep ⟨R,order,collapse,_⟩ := cert.collapse_l hZF
  have well := order.isSetCodedWellOrder hZF cert.1
  have value p (hp : M.mem p X) d (pd : Rd_entry_d p d F) :
      ∃ x y, KPair_d M p x y ∧ Oc_pair_d I x y d := by
    obtain_dep ⟨x,_,y,_,pair⟩ := cert.2.1.1 p hp
    exact_pack ⟨x,y,pair,t,p,pair,cert.1,X,R,order,hp,collapse.collapseValue_of_pairMember hZF I well hp pd⟩
  constructor
  · rintro ⟨code,hc⟩
    obtain_dep ⟨p,hp,pc⟩ := cert.2.2.2.2.1 c hc
    obtain_dep ⟨x,y,pair,code'⟩ := value p hp c pc
    obtain_dep ⟨ex,ey⟩ := oc_pair_injective_l I hZF code' code
    subst x y
    exact ⟨p,hp,pair,pc⟩
  · rintro ⟨p,hp,pair,pc⟩
    obtain_dep ⟨x,y,pair',code⟩ := value p hp c pc
    obtain_dep ⟨ex,ey⟩ := kpair_injective_l M pair' pair
    subst x y
    exact ⟨code,(cert.2.2.2.1.bound_l pc).2⟩

end YesMetaZFC.SetTheory
end _merged_1_SquareCertificate
