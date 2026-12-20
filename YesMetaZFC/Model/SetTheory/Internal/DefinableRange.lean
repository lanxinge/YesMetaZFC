import YesMetaZFC.Model.SetTheory.Internal.DefinableRelation

/-! # 可定义的截面族仍有可定义的隶属表

设 f 把 X 映满传递集 B。以 X 上的二元关系 H 给每个 p 指定新集合
g(p) = {f(s) | H(p,s)}。用旧隶属表比较名字的所有前驱，便能判定
g(p) ∈ g(q)。无需 f 单射，也无需 H 对等价名字封闭。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

variable (e : Extensional M) in
/-- 把实际的满射及其内部可定义的隶属表一同保留。 -/
set_predicate Idf_pres_d / idf_pres_m (ω X R E B f Q) in M using I,e :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,X,B) ∧
    (∀ y ∈ B, ∃ s ∈ X, st_entry(s,y,f)) ∧ Idf_rel_d(ω,X,R,E,Q) ∧
    ∀ s t u v, st_entry(s,u,f) → st_entry(t,v,f) → (st_entry(s,t,Q) ↔ u ∈ v)⟫

def Idf_cut_d (X f : M.Domain) (H : M.Domain → M.Domain → Prop) (p y : M.Domain) : Prop :=
  ∀ x, M.mem x y ↔ ∃ s, M.mem s X ∧ M.PairMember I s x f ∧ H p s

variable {I} {b : Idf_base_m I} {D H : M.Domain → M.Domain → Prop}

namespace Idf_base_m
def test (b : Idf_base_m I) (D : M.Domain → M.Domain → Prop) : Prop :=
  b.defines (fun x : Fin 2 → M.Domain => D (x 0) (x 1))

theoremₛ test.use_l {d} (h : b.test D) (i j : Fin d) :
    b.defines (fun x => D (x i) (x j)) :=
  defines.rename_l h (Fin.cases i (fun _ => j))

end Idf_base_m

private def Idf_equal_d (X : M.Domain) (D : M.Domain → M.Domain → Prop) (s t : M.Domain) : Prop :=
  ∀ u, M.mem u X → (D u s ↔ D u t)

private def Idf_edge_d (X : M.Domain) (D H : M.Domain → M.Domain → Prop) (p q : M.Domain) : Prop :=
  ∃ s, M.mem s X ∧ H q s ∧ ∀ r, M.mem r X → (D r s ↔
    ∃ t, M.mem t X ∧ H p t ∧ Idf_equal_d X D r t)

variable (Z : M.Models ZF)
include Z

private theoremₛ idf_edge_test_l (d : b.test D) (h : b.test H) : b.test (Idf_edge_d b.X D H) := by
  -- 依次在 p,q 前压入 s,r,t,u。u 用来比较 r 和 t 的前驱。
  have eq := ((d.use_l (0 : Fin 6) 2).iff_l Z (d.use_l 0 1)).all_l Z
  have hit := ((h.use_l (3 : Fin 5) 0).and_l Z eq).ex_l Z
  have same := ((d.use_l (0 : Fin 4) 1).iff_l Z hit).all_l Z
  exact ((h.use_l (2 : Fin 3) 0).and_l Z same).ex_l Z

variable {B f : M.Domain} (tr : M.TransitiveSet B) (fn : M.IsSetFunctionFromTo I f b.X B)
  (onto : M.IsSetSurjectiveOnto I f b.X B)
  (edge : ∀ ⦃s t u v⦄, M.PairMember I s u f → M.PairMember I t v f → (D s t ↔ M.mem u v))
include tr fn onto edge

private theoremₛ idf_equal_l {s t u v} (su : M.PairMember I s u f) (tv : M.PairMember I t v f) :
    Idf_equal_d b.X D s t ↔ u = v := by
  refine ⟨fun eq => Z.1.eq_of_same_members u v fun x => ⟨fun xu => ?_,fun xv => ?_⟩,?_⟩
  · obtain_dep ⟨r,rx,ru⟩ := onto x (tr u (fn.output_mem_of_pairMember su) x xu)
    exact (edge ru tv).mp ((eq r rx).mp ((edge ru su).mpr xu))
  · obtain_dep ⟨r,rx,rv⟩ := onto x (tr v (fn.output_mem_of_pairMember tv) x xv)
    exact (edge rv su).mp ((eq r rx).mpr ((edge rv tv).mpr xv))
  · rintro rfl r rx
    obtain_dep ⟨_,_,rw⟩ := fn.2.2 r rx
    exact (edge rw su).trans (edge rw tv).symm

private theoremₛ idf_edge_l {p q u v} (pu : Idf_cut_d I b.X f H p u) (qv : Idf_cut_d I b.X f H q v) :
    Idf_edge_d b.X D H p q ↔ M.mem u v := by
  rw [qv u]
  have value r x (rx : M.PairMember I r x f) :
      (∃ t, M.mem t b.X ∧ H p t ∧ Idf_equal_d b.X D r t) ↔ M.mem x u := by
    rw [pu x]
    constructor
    · rintro ⟨t,tx,pt,rt⟩
      obtain_dep ⟨y,_,ty⟩ := fn.2.2 t tx
      obtain rfl := (idf_equal_l Z tr fn onto edge rx ty).mp rt
      exact ⟨t,tx,ty,pt⟩
    · rintro ⟨t,tx,ty,pt⟩
      exact ⟨t,tx,pt,(idf_equal_l Z tr fn onto edge rx ty).mpr rfl⟩
  constructor
  · rintro ⟨s,sx,qs,same⟩
    obtain_dep ⟨y,yb,sy⟩ := fn.2.2 s sx
    have eq : y = u := by
      apply Z.1.eq_of_same_members
      intro x
      have read r (rx : M.PairMember I r x f) :=
        ((edge rx sy).symm.trans (same r (fn.input_mem_of_pairMember rx))).trans (value r x rx)
      constructor
      · intro xy
        obtain_dep ⟨r,_,rx⟩ := onto x (tr y yb x xy)
        exact (read r rx).mp xy
      · intro xu
        obtain_dep ⟨r,_,rx,_⟩ := (pu x).mp xu
        exact (read r rx).mpr xu
    exact ⟨s,sx,eq ▸ sy,qs⟩
  · rintro ⟨s,sx,su,qs⟩
    refine ⟨s,sx,qs,fun r rx => ?_⟩
    obtain_dep ⟨x,_,rv⟩ := fn.2.2 r rx
    exact (edge rv su).trans (value r x rv).symm

/-- 在地模型内同时分离全部截面，取实际值域，并编出下一次可以调用的程序。 -/
theoremₛ idf_range_l (d : b.test D) (h : b.test H) :
    ∃ C g Q, Idf_pres_d I b.ω b.X b.R b.E C g Q ∧
      ∀ p y, M.PairMember I p y g → Idf_cut_d I b.X f H p y := by
  obtain_dep ⟨L,_,_,hl⟩ := Idf_base_m.defines.relation_l Z (P := H) h
  obtain_dep ⟨Q,defQ,_,hq⟩ := Idf_base_m.defines.relation_l Z
    (P := Idf_edge_d b.X D H) (idf_edge_test_l Z d h)
  let X := b.X
  obtainₛ P,pow := ⟪𝒫(B)⟫
  obtainₛ (point) g,gn,row := ⟪p ∈ X ↦ y ∈ P | ∀ x, x ∈ y ↔ x ∈ B ∧
    ∃ s ∈ X, st_entry(s,x,f) ∧ st_entry(p,s,L)⟫ using I
  case value =>
    intro p _
    obtainₛ y,read := ⟪x ∈ B | ∃ s ∈ X, st_entry(s,x,f) ∧ st_entry(p,s,L)⟫ using I
    exact ⟨y,(pow y).mpr (fun x xy => ((read x).mp xy).1),read,
      fun z hz => Z.1.eq_of_same_members y z fun x => (read x).trans (hz x).symm⟩
  have cut p y (py : M.PairMember I p y g) : Idf_cut_d I X f H p y := by
    obtain ⟨px,val⟩ := (row p y).mp py
    intro x
    refine (val x).trans ⟨fun ⟨_,s,sx,sy,ps⟩ => ⟨s,sx,sy,(hl p s px sx).mp ps⟩,?_⟩
    rintro ⟨s,sx,sy,ps⟩
    exact ⟨fn.output_mem_of_pairMember sy,s,sx,sy,(hl p s px sx).mpr ps⟩
  obtainₛ C,ran := ⟪ranₛ(g)⟫ via Z, gn
  refine ⟨C,g,Q,⟨⟨gn.1,gn.2.1,?_⟩,?_,defQ,?_⟩,cut⟩
  · intro p px
    obtain_dep ⟨y,_,py⟩ := gn.2.2 p px
    exact ⟨y,(ran y).mpr ⟨p,py⟩,py⟩
  · intro y yc
    obtain_dep ⟨p,py⟩ := (ran y).mp yc
    exact ⟨p,gn.input_mem_of_pairMember py,py⟩
  · intro p q u v pu qv
    exact (hq p q (gn.input_mem_of_pairMember pu) (gn.input_mem_of_pairMember qv)).trans
      (idf_edge_l Z tr fn onto edge (cut p u pu) (cut q v qv))

end YesMetaZFC.SetTheory.Internal
