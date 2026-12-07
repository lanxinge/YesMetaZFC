import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchPrefixJoin
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 把同枝有限检验转成阶段编号与代表编号 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate It_prefix_decode_d / it_prefix_decode_m (F p u) in M using Z.1 :=
  ⟪∃ i k v, kpair0_sat_l(p,i,k) ∧ kpair0_sat_l(u,i,v) ∧ rd_entry0_sat_l(v,k,F)⟫

private set_predicate It_prefix_coded_row_d / it_prefix_coded_row_m (E L n p) in M using Z, Z.1 :=
  ⟪∃ u, rd_entry0_sat_l(n,u,L) ∧ it_prefix_decode_sat_l(E,p,u)⟫

/-- 根据同一实际对象单射读取各行和各边。字母的第一坐标是阶段，第二坐标是代表编号。 -/
structure It_prefix_codes_d (ω o Q G B A₀ S₀ x E D H : M.Domain) : Prop where
  pair : M.IsCartesianProduct I D ω ω
  function : M.IsSetFunctionFromTo I H ω D
  row : ∀ n p, Rd_entry_d n p H → ∃ u,
    It_prefix_decode_d E p u ∧ It_prefix_test_d Z ω o Q G B A₀ S₀ x n u
  link : ∀ n m p q u v, M.mem n m → Rd_entry_d n p H → Rd_entry_d m q H →
    It_prefix_decode_d E p u → It_prefix_decode_d E q v → It_prefix_link_d Z Q G u v

private theorem it_prefix_decode_unique_l {ω V E p u v : M.Domain}
    (inj : M.IsSetInjectionFromTo I E V ω) (h : It_prefix_decode_d E p u) (k : It_prefix_decode_d E p v) : u = v := by
  obtain_dep ⟨i,n,a,pin,uia,an⟩ := h
  obtain_dep ⟨j,m,b,pjm,vjb,bm⟩ := k
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pin pjm
  have eq := inj.2 a b n an bm
  exact kpair_unique_l M Z.1 uia (eq.symm ▸ vjb)

/-- 已通过的编号检验直接恢复实际代表图，只用编号的单射性。 -/
theorem It_prefix_codes_d.tests_l (CM : M.Models ZFC) {ω o Q G B A₀ S₀ x E V D H : M.Domain}
    (inj : M.IsSetInjectionFromTo I E V ω) (test : It_prefix_codes_d Z ω o Q G B A₀ S₀ x E D H) :
    ∃ C L, It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L := by
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => H),fun _ => H⟩
  -- 读编号列的实际图时，公式交换编号和代表的角色。
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
    (it_prefix_decode_m (.bound 3) .newest (.bound 1))) }
  have sat n u : ψ.denote ρ n u ↔ ∃ p, Rd_entry_d n p H ∧ It_prefix_decode_d E p u := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,it_prefix_decode_sat_l Z]; rfl
  obtain_dep ⟨C,L,fn,read⟩ := ZFC.collect_choice_l I CM ψ ρ ω (by
    intro n nw
    obtain_dep ⟨p,_,np⟩ := test.function.2.2 n nw
    obtain_dep ⟨u,pu,_⟩ := test.row n p np
    exact ⟨u,(sat n u).mpr ⟨p,np,pu⟩⟩)
  refine ⟨C,L,fn,?_,?_⟩
  · intro n u nu
    obtain_dep ⟨p,np,pu⟩ := (sat n u).mp (read n u nu)
    obtain_dep ⟨v,pv,ok⟩ := test.row n p np
    exact it_prefix_decode_unique_l Z inj pv pu ▸ ok
  · intro n m u v nm nu mv
    obtain_dep ⟨p,np,pu⟩ := (sat n u).mp (read n u nu)
    obtain_dep ⟨q,mq,qv⟩ := (sat m v).mp (read m v mv)
    exact test.link n m p q u v nm np mq pu qv

/-- 统一对象编号在选择实数、树和枝以前固定。有限检验与编号列双向等价。 -/
theorem it_prefix_codes_iff_l (CM : M.Models ZFC) {ω T o Q G B A₀ S₀ x E V : M.Domain}
    (diagram : It_diagram_d I ω ω T Q G) (inj : M.IsSetInjectionFromTo I E V ω)
    (cover : ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → M.MemberSubset X V) :
    (∃ C L, It_prefix_tests_d Z ω o Q G B A₀ S₀ x C L) ↔
    ∃ D H, It_prefix_codes_d Z ω o Q G B A₀ S₀ x E D H := by
  constructor
  · rintro ⟨C,L,tests⟩
    obtain_dep ⟨D,pair⟩ := ZF.exists_cartesianProduct Z I ω ω
    let ρ : Env M 2 := ⟨Fin.cases E (fun _ => L),fun _ => L⟩
    let φ : BinarySchema 2 := { code := closedₛ it_prefix_coded_row_m (.bound 2) (.bound 3) (.bound 1) .newest }
    have sat n p : φ.denote ρ n p ↔ It_prefix_coded_row_d E L n p := readₛ it_prefix_coded_row_sat_l Z ..
    have total n (nw : M.mem n ω) : ∃ p, M.mem p D ∧ φ.denote ρ n p := by
      obtain_dep ⟨u,_,nu⟩ := tests.function.2.2 n nw
      obtain_dep ⟨i,v,_,c,X,R,_,_,_,_,_,_,uv,ib,_,_,ic,mdl,_,_,_,_,_,_,fv,_⟩ := tests.row n u nu
      have iw := (diagram.model_domain i).mpr ⟨c,ic⟩
      obtain_dep ⟨k,kw,vk⟩ := inj.1.2.2 v (cover i c X R ic mdl.1 v (fv.1 2))
      obtain_dep ⟨p,ip⟩ := (I).total i k
      exact ⟨p,(pair p).mpr ⟨i,iw,k,kw,ip⟩,(sat n p).mpr ⟨u,nu,i,k,v,ip,uv,vk⟩⟩
    obtain_dep ⟨H,fn,read⟩ := ZFC.uniformize_formula_l I CM φ ρ total
    refine_pack ⟨D,H,pair,fn,?_,?_⟩
    · intro n p np
      obtain_dep ⟨u,nu,pu⟩ := (sat n p).mp (read n p np)
      exact ⟨u,pu,tests.row n u nu⟩
    · intro n m p q u v nm np mq pu qv
      obtain_dep ⟨a,na,pa⟩ := (sat n p).mp (read n p np)
      obtain_dep ⟨b,mb,qb⟩ := (sat m q).mp (read m q mq)
      exact tests.link n m u v nm (it_prefix_decode_unique_l Z inj pa pu ▸ na)
        (it_prefix_decode_unique_l Z inj qb qv ▸ mb)
  · rintro ⟨D,H,test⟩
    exact test.tests_l Z CM inj

end YesMetaZFC.SetTheory.LargeCardinal
