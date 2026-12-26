import YesMetaZFC.SetTheory.Descriptive.Scale.LeastPrefix
open scoped YesMetaZFC.Tactic.Slim

/-! # 最左分支比较的单实数查询

位置零存放比较长度，奇数位置存放第二个实数，正偶数位置存放第一个实数。
两张位置表也是实数，因而在有相同实数的模型中可以直接使用。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Mq_slots_d (ω L R : M.Domain) : Prop where
  left : M.IsSetInjectionFromTo I L ω ω
  right : M.IsSetInjectionFromTo I R ω ω
  separate : ∀ i j v, Rd_entry_d i v L → Rd_entry_d j v R → False
  skip : ∀ o, (∀ x, ¬ M.mem x o) → ∀ i, ¬ Rd_entry_d i o L ∧ ¬ Rd_entry_d i o R
  cover : ∀ o, (∀ x, ¬ M.mem x o) → ∀ i, M.mem i ω →
    i = o ∨ (∃ j, Rd_entry_d j i L) ∨ (∃ j, Rd_entry_d j i R)

set_predicate Mq_code_d / mq_code_m (ω L R z n x y) in M :=
  ⟪(∃ o, Formula.satisfies_isEmpty_iff(o) ∧ Rd_entry_d(o,n,z)) ∧
    Cp0_d(ω,ω,ω,L,z,x) ∧ Cp0_d(ω,ω,ω,R,z,y)⟫

set_predicate Mq_query_d / mq_query_m (ω a z) in M using I, Z.1 :=
  ⟪∃ θ T L R Y F, Rd_quad_d(a,θ,T,L,R) ∧
    Formula.satisfies_isCartesianProduct_iff(Y,ω,θ) ∧ Fseq_space_d(ω,Y,F) ∧ Tree_d(F,T) ∧
    Fn0_d(ω,ω,L) ∧ Fn0_d(ω,ω,R) ∧ Fn0_d(ω,ω,z) ∧
    ∃ n ∈ ω, ∃ x y, Mq_code_d(ω,L,R,z,n,x,y) ∧ Sm_less_d(ω,θ,Y,F,T,n,x,y)⟫

variable {ω L R z n x y : M.Domain}

theoremₛ mq_slots_l (hw : M.IsOmega ω) : ∃ L R, Mq_slots_d Z ω L R := by
  obtain ⟨A,B,clock⟩ := alt_exists_l Z hw
  obtainₛ (point) L,fn,law := ⟪i ∈ ω ↦ a ∈ ω |
    ∃ j, Formula.satisfies_isSuccessor_iff(j,i) ∧ Rd_entry_d(j,a,A)⟫ using I
  case value =>
    intro i hi
    obtain ⟨j,sj,hj⟩ := hw.1.2 i hi
    obtain ⟨a,ha,ja⟩ := clock.first.1.2.2 j hj
    refine ⟨a,ha,⟨j,sj,ja⟩,?_⟩
    rintro b ⟨m,sm,mb⟩
    obtain rfl := sj.eq Z.1 sm
    exact clock.first.1.1.2 _ _ _ ja mb
  refine ⟨L,B,⟨fn,?_⟩,clock.second,?_,?_,?_⟩
  · intro i j v iv jv
    obtain ⟨iw,r,ri,rv⟩ := (law _ _).mp iv
    obtain ⟨_,s,sj,sv⟩ := (law _ _).mp jv
    obtain rfl := clock.first.2 _ _ _ rv sv
    exact ri.predecessor_eq Z.1 ((hw.isOrdinal k).mem iw) sj
  · intro i j v iv jv
    obtain ⟨_,r,_,rv⟩ := (law _ _).mp iv
    exact clock.odd_l Z hw _ _ jv (clock.even_l Z hw _ _ rv)
  · intro o ho i
    refine ⟨fun io => ?_,fun io => clock.odd_l Z hw _ _ io (gm_even_zero_l I Z hw ho)⟩
    obtain ⟨_,r,ri,ro⟩ := (law _ _).mp io
    obtain rfl := clock.first.2 _ _ _ ro (clock.zero o ho)
    exact ho i ri.predecessor_mem
  · intro o ho i hi
    rcases clock.cover_l Z hw i hi with ⟨r,ri⟩ | right
    · by_cases h : ∃ x, M.mem x r
      · obtain ⟨j,hj,sj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z
          (clock.first.1.input_mem_of_pairMember ri) h
        exact .inr (.inl ⟨j,(law _ _).mpr ⟨hj,r,sj,ri⟩⟩)
      · obtain rfl := Z.1.eq_of_same_members r o fun x =>
          iff_of_false (fun hx => h ⟨x,hx⟩) (ho x)
        exact .inl (clock.first.1.1.2 _ _ _ ri (clock.zero _ ho))
    · exact .inr (.inr right)

theoremₛ Mq_code_d.unique_l {n' x' y'} (slots : Mq_slots_d Z ω L R) (fz : Fn0_d ω ω z)
    (h : Mq_code_d ω L R z n x y) (g : Mq_code_d ω L R z n' x' y') :
    n = n' ∧ x = x' ∧ y = y' := by
  obtain ⟨⟨o,ho,on⟩,a,b⟩ := h
  obtain ⟨⟨o',ho',on'⟩,a',b'⟩ := g
  obtain rfl := Z.1.eq_of_same_members o o' fun x => iff_of_false (ho x) (ho' x)
  exact ⟨(fn0_function_l k fz).1.2 _ _ _ on on',
    cp0_unique_l Z.1 (fn0_of_function_l k slots.left.1) fz a a',
    cp0_unique_l Z.1 (fn0_of_function_l k slots.right.1) fz b b'⟩

theoremₛ Mq_slots_d.write_l (hw : M.IsOmega ω) (slots : Mq_slots_d Z ω L R) (hn : M.mem n ω)
    (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y) :
    ∃ z, Fn0_d ω ω z ∧ Mq_code_d ω L R z n x y := by
  obtain ⟨o,ho,ow⟩ := hw.1.1
  obtainₛ z,fn,law := ⟪i ∈ ω ↦ a ∈ ω |
    (i = o ∧ a = n) ∨ (∃ j, Rd_entry_d(j,i,L) ∧ Rd_entry_d(j,a,x)) ∨
      (∃ j, Rd_entry_d(j,i,R) ∧ Rd_entry_d(j,a,y))⟫ using I
  case total =>
    intro i hi
    rcases slots.cover o ho i hi with rfl | ⟨j,ji⟩ | ⟨j,ji⟩
    · exact ⟨n,Or.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨a,_,ja⟩ := fx.2.1 j (slots.left.1.input_mem_of_pairMember ji)
      exact ⟨a,Or.inr (.inl ⟨j,ji,ja⟩)⟩
    · obtain ⟨a,_,ja⟩ := fy.2.1 j (slots.right.1.input_mem_of_pairMember ji)
      exact ⟨a,Or.inr (.inr ⟨j,ji,ja⟩)⟩
  case unique =>
    intro i _ a b ha hb
    rcases ha with ⟨rfl,rfl⟩ | ⟨j,ji,ja⟩ | ⟨j,ji,ja⟩ <;>
      rcases hb with ⟨io,ba⟩ | ⟨l,li,lb⟩ | ⟨l,li,lb⟩
    · exact ba.symm
    · exact ((slots.skip _ ho l).1 li).elim
    · exact ((slots.skip _ ho l).2 li).elim
    · exact ((slots.skip _ ho j).1 (io ▸ ji)).elim
    · obtain rfl := slots.left.2 _ _ _ ji li
      exact (fn0_function_l k fx).1.2 _ _ _ ja lb
    · exact (slots.separate _ _ _ ji li).elim
    · exact ((slots.skip _ ho j).2 (io ▸ ji)).elim
    · exact (slots.separate _ _ _ li ji).elim
    · obtain rfl := slots.right.2 _ _ _ ji li
      exact (fn0_function_l k fy).1.2 _ _ _ ja lb
  case bound =>
    rintro _ _ _ (⟨_,rfl⟩ | ⟨_,_,ja⟩ | ⟨_,_,ja⟩)
    · exact hn
    · exact (fx.bound_l ja).2
    · exact (fy.bound_l ja).2
  refine ⟨z,fn0_of_function_l k fn,⟨o,ho,(law _ _).mpr ⟨ow,Or.inl ⟨rfl,rfl⟩⟩⟩,
    ⟨fx,fun j hj => ?_⟩,⟨fy,fun j hj => ?_⟩⟩
  · obtain ⟨i,hi,ji⟩ := slots.left.1.2.2 j hj
    obtain ⟨a,ha,ja⟩ := fx.2.1 j hj
    exact ⟨i,hi,a,ha,ji,(law _ _).mpr ⟨hi,Or.inr (.inl ⟨j,ji,ja⟩)⟩,ja⟩
  · obtain ⟨i,hi,ji⟩ := slots.right.1.2.2 j hj
    obtain ⟨a,ha,ja⟩ := fy.2.1 j hj
    exact ⟨i,hi,a,ha,ji,(law _ _).mpr ⟨hi,Or.inr (.inr ⟨j,ji,ja⟩)⟩,ja⟩

end YesMetaZFC.SetTheory.Descriptive
