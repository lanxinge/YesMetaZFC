import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePrincipal

/-! # 共同赋值的自然数前缀与层族
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X e R d f P i δ A n t H q p B Q K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (rank : V_d I δ X) (src : Ep_source_d I ω d K X R)
include rank src

/-- 当两端都在秩层中，源里的乘积界住任意一张外部给定的函数图。 -/
theoremₛ Ep_source_d.graph_mem_l (ax : M.mem A X) (bx : M.mem B X)
    (fn : Fn0_d A B f) : M.mem f X := by
  haveₛ⟨P,px,pair⟩ := (src.algebra_l k).product A B ax bx
  exact v_subset_mem_l I rank px fun p pf => (pair p).mpr (fn.1 _ pf)

/-- 取位置串 qₙ = idₙ，使赋值在第 n 行恰好读出长度为 n 的前缀。 -/
theoremₛ Ep_source_d.prefix_l :
    ∃ Q, Ek_positions_d ω X Q ∧ ∀ n q, Rd_entry_d n q Q → Fn0_d n ω q ∧ ∀ i, M.mem i n → Rd_entry_d i i q := by
  obtainₛ (point) Q,fq,read := ⟪n ∈ ω ↦ q ∈ K | Fn0_d(n,ω,q) ∧
    ∀ i ∈ n, rd_entry0_sat_l(i,i,q)⟫ using I
  case value =>
    intro n nw
    have nω := src.omega.transitive k _ nw
    haveₛ⟨q,fn,id⟩ := fn0_identity_l k n
    have fw := fn.mono_target_l nω
    have qk := (src.finite_l k q).mpr ⟨n,nw,fn0_function_l k (fw.mono_target_l src.below)⟩
    refine ⟨q,qk,⟨fw,fun i hi => (id _ _).mpr ⟨hi,rfl⟩⟩,?_⟩
    rintro p ⟨fp,fix⟩
    exact fw.ext_l Z.1 fp fun i hi => ⟨i,(id _ _).mpr ⟨hi,rfl⟩,fix _ hi⟩
  have fn := fn0_of_function_l k fq
  have qx := src.graph_mem_l Z rank src.omega_mem src.finite.mem_l fn
  exact ⟨Q,⟨qx,fn.mono_target_l (src.transitive _ src.finite.mem_l),
    fun n q nq => ⟨n,((read _ _).mp nq).1,((read _ _).mp nq).2.1⟩⟩,
    fun _ _ e => ((read _ _).mp e).2⟩

theoremₛ Ef_levels_d.list_l (lim : M.IsLimitOrdinal δ) (levels : Ef_levels_d ω d H) :
    Ek_list_d ω d X H := by
  haveₛ⟨_,fn⟩ := levels.1
  obtainₛ P,pow := ⟪𝒫(K)⟫
  have px := v_power_mem_l I rank lim src.finite.mem_l pow
  have low n A (na : Rd_entry_d n A H) t (ta : M.mem t A) : Eg_tuple_d ω d t :=
    ⟨n,(fn.bound_l na).1,levels.2 _ _ na _ ta⟩
  have fp : Fn0_d ω P H := fn.retarget_l (by
    intro n A na
    exact (pow _).mpr fun t ta => (src.finite_l k _).mpr
      ⟨n,(fn.bound_l na).1,fn0_function_l k (levels.2 _ _ na _ ta)⟩)
  exact ⟨src.graph_mem_l Z rank src.omega_mem px fp,fp.mono_target_l (src.transitive _ px),low⟩

variable {μ E P C B U g r p p' F : M.Domain}
/-- 用同一张表处理整列前缀。反射回来的赋值不能按行另选，
因此给出有限支撑测度族的真正共同纤维。 -/
theoremₛ Ek_family_d.countable_l (lim : M.IsLimitOrdinal δ) (mx : M.mem μ X)
    (row : Ek_reflect_d ω P d μ X X E) (fam : Ek_family_d ω d μ E F)
    (H f : M.Domain) (levels : Ef_levels_d ω d H) (fiber : Es_fiber_d I ω μ F H f) :
    ∃ g, Ef_fiber_d ω d H g := by
  haveₛ⟨_,_,table,_,_,_,_,_,_,_,_,_,joint⟩ := row
  haveₛ⟨Q,pos,fix⟩ := src.prefix_l Z rank
  have list := levels.list_l Z rank src lim
  haveₛ⟨_,C,out,send,back⟩ := joint H Q list pos
  have fx := src.graph_mem_l Z rank src.omega_mem mx fiber.1
  have sol : Ek_solution_d ω μ C Q f := by
    refine ⟨fiber.1,?_⟩
    intro n B q nb nq
    have nw := (out.2.1.bound_l nb).1
    haveₛ⟨A,a,U,na,fa,sub,au,large⟩ := fiber.2 n nw
    have fq := (fix _ _ nq).1
    have ab := ((fam.at_l Z au fa).test_l Z table (levels.2 _ _ na) (send _ _ _ na nb)).mp large
    refine ⟨n,a,fq,ab,fa,?_⟩
    intro i hi
    haveₛ⟨x,xm,ix⟩ := fa.2.1 _ hi
    exact ⟨i,src.omega.transitive k _ nw _ hi,x,xm,(fix _ _ nq).2 i hi,
      ix.imp fun p h => ⟨h.1,sub _ h.2⟩,ix⟩
  haveₛ⟨g,_,fg,read⟩ := back f fx sol
  refine ⟨g,fg,?_⟩
  intro n nw
  haveₛ⟨A,_,na⟩ := list.2.1.2.1 _ nw
  haveₛ⟨q,_,nq⟩ := pos.2.1.2.1 _ nw
  haveₛ⟨r,t,fq,ta,cp⟩ := read n A q na nq
  have ft := levels.2 _ _ na t ta
  obtain rfl := ft.domain_eq_l Z.1 cp.1
  refine ⟨A,t,na,ta,ft,?_⟩
  intro p pt
  haveₛ⟨i,hi,x,_,key⟩ := ft.1 _ pt
  have ig := (cp.value_l fq fg ((fix _ _ nq).2 _ hi)).mp (show Rd_entry_d i x t from ⟨p,key,pt⟩)
  haveₛ⟨p',key',pg⟩ := ig
  exact I.unique key' key ▸ pg

end YesMetaZFC.SetTheory.LargeCardinal
