import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateChain
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateRows
import YesMetaZFC.SetTheory.Card.FiniteParameters

/-! # 两条反射链在同一个前缀同步

第二壳包含第一链和最终图本身，且逐点读出所有小成员。其在 μ 上的迹
给出切点，两个壳的交正是该前缀。预留时用的逆坍塌因而等于实际复合图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ B p : M.Domain} {Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
include hw wm reg

private theoremₛ dj_second_hull_l (Φ : List Lr_formula) (S : List M.Domain) :
    ∃ A σ, Lr_map_d k ω A σ Φ ∧ Fc_below_d I ω μ A ∧
      (∀ y ∈ S, ∃ x, Rd_entry_d x y σ) ∧
      ∀ {a b}, Rd_entry_d a b σ → Fc_below_d I ω μ b → ∀ y, M.mem y b → ∃ x, Rd_entry_d x y σ := by
  obtain_dep ⟨U,fin,read⟩ := ZF.finite_params_l I Z hw S.get
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  obtainₛ V,put := ⟪ω ∪ {ω}⟫
  obtainₛ T,un := ⟪V ∪ U⟫
  have sv := ZF.infinite_insert_l I Z hw inf inf.2 put
  have size := ZF.infinite_union_two_l I Z hw inf sv (ZF.finite_countable_l I Z hw fin) un
  obtain_dep ⟨A,σ,map,small,hit,absorb⟩ := ZFC.lr_absorb_l C hw wm reg Φ
    (show Fc_below_d I ω μ T from ⟨ω,wm,inf,size⟩)
    (fun i iw => (un i).mpr (.inl ((put i).mpr (.inl iw)))) ((un ω).mpr (.inl ((put ω).mpr (.inr rfl))))
  exact ⟨A,σ,map,small,fun y hy => hit y ((un y).mpr (.inr ((read y).mpr (List.mem_iff_get.mp hy)))),absorb⟩

/-- 给出任意有限组晚到的参数。同步得到第二壳、早期壳的逆坍塌、
两图的交换等式，以及最终壳逐点命中的早期预留。 -/
theoremₛ Dj_prepared_d.sync_l (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
    (Φ : List Lr_formula) (S : List M.Domain) :
    ∃ A σ u j P, Lr_map_d k ω A σ Φ ∧ Fc_below_d I ω μ A ∧ Rd_entry_d u B σ ∧
      Lr_inverse_d k P u j ∧ (∀ y ∈ S, ∃ x, Rd_entry_d x y σ) ∧
      (∀ x y, Rd_entry_d x y j ↔ M.mem x u ∧ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d z y p) ∧
      ∀ τ, M.mem τ P → ∀ Q, M.mem Q P → ∀ N, M.mem N P →
        ∃ O, Dj_reserve_d k ω μ τ Q N u j O ∧ ∀ s, M.mem s O → ∃ x, Rd_entry_d x s p := by
  obtain_dep ⟨H,R,L,bij,chain⟩ := prep
  let E := [μ,R,L,H,B,p]
  obtain_dep ⟨A,σ,m,small,hit,all⟩ := dj_second_hull_l C hw wm reg Φ (E ++ S)
  have base y (hy : y ∈ E) := hit y (List.mem_append_left _ hy)
  obtain_dep ⟨_,mm⟩ := base μ (by simp [E])
  obtain_dep ⟨_,rr⟩ := base R (by simp [E])
  obtain_dep ⟨_,ll⟩ := base L (by simp [E])
  obtain_dep ⟨_,hh⟩ := base H (by simp [E])
  obtain_dep ⟨u,ub⟩ := base B (by simp [E])
  obtain_dep ⟨_,pp⟩ := base p (by simp [E])
  obtain_dep ⟨ξ,P,xm,part,cut⟩ := m.intersection_l Z hw wm reg.isCardinal small @all
    chain.toLr_chain_d mm rr ll
  obtain_dep ⟨j,inv,comp⟩ := m.factor_l Z hw top bij ub hh pp cut
  refine ⟨A,σ,u,j,P,m,small,ub,inv,fun y hy => hit y (List.mem_append_right _ hy),comp,?_⟩
  intro τ tp Q qp N np
  obtain_dep ⟨O,res,sub⟩ := chain.reserve xm part u j inv τ tp Q qp N np
  exact ⟨O,res,fun x xo => (bij.2 x (sub x xo)).imp fun _ h => h.2⟩

variable {η τ R Q L N a X Y r D E : M.Domain}
  (top : Lr_map_d k ω B p Ψ) (prep : Dj_prepared_d k ω μ B p)
  (et : Rd_entry_d η τ p) (rq : Rd_entry_d R Q p) (ln : Rd_entry_d L N p)
  (lev : Ja_value_d R η L) (gap : Ra_first_gap_d R η L a X Y) (cut : M.IsRestrictionOf I r p L)
include top prep et rq ln lev gap cut

/-- 同一份压回的源。一方面预留坐标排除了全部早期下降链，另一方面
若顶层不良基，原反证沿第二图的逆像在该源上给出一条下降链。 -/
theoremₛ Dj_prepared_d.successor_wf_l (raw : Dj_gap_raw_d η Y Y r D E) : Wf_rel_d D E := by
  have dc := ZFC.dc_l I C hw
  apply wf_of_no_desc_l Z dc
  intro w fn desc
  obtain_dep ⟨O,pts,_⟩ := raw.points_l Z hw fn
  have bad := dj_gap_bad_iff_l.mpr ⟨D,E,raw,fn,desc,pts⟩
  obtain_dep ⟨_,_,_,_,_,_,_,_,map,_⟩ := top.graph
  have partfn := cut.isSetFunctionFromTo map.1.1 (top.trans L (top.src_l ln))
  have inside := (fn0_of_function_l k partfn).retarget_l (C := N) fun i y iy => by
    obtain ⟨il,ip⟩ := (cut.2 _ _).mp iy
    exact (top.mem_l Z hw ip ln).mp il
  have tl := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) := top.delta_l Z hw φ c d
  have tn : M.TransitiveSet N := by transferₛ from tl via delta using [ln] reading Formula.satisfies_isTransitive_iff
  obtain_dep ⟨G,rows⟩ := bad.rows_l k tn (fn0_function_l k inside)
  -- 反证图作为对象进入第二个壳，无须把第一条链本身逐点收进来。
  let S := [η,R,L,a,N,r,G,w]
  obtain_dep ⟨A,σ,u,j,P,m,⟨ν,vm,_,low⟩,ub,inv,hit,comp,reserve⟩ := prep.sync_l C hw wm reg top [] S
  obtain_dep ⟨θ,te⟩ := hit η (by simp [S])
  obtain_dep ⟨R₀,rr⟩ := hit R (by simp [S])
  obtain_dep ⟨H,hl⟩ := hit L (by simp [S])
  obtain_dep ⟨b,ba⟩ := hit a (by simp [S])
  obtain_dep ⟨N₀,nn⟩ := hit N (by simp [S])
  obtain_dep ⟨r₀,rp⟩ := hit r (by simp [S])
  obtain_dep ⟨G₀,gg⟩ := hit G (by simp [S])
  obtain_dep ⟨w₀,ww⟩ := hit w (by simp [S])
  have join {x y z} (xy : Rd_entry_d x y σ) (yz : Rd_entry_d y z p) : Rd_entry_d x z j :=
    (comp x z).mpr ⟨(m.mem_l Z hw xy ub).mpr (top.src_l yz),y,xy,yz⟩
  have commute : ∀ ⦃x z⦄, Rd_entry_d x z j → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p :=
    fun _ _ xz => ((comp _ _).mp xz).2
  have atP {x y} (xy : Rd_entry_d x y j) := inv.2.1.1.output_mem_of_pairMember xy
  obtain_dep ⟨T,⟨_,_,res,_,sub,_⟩,got⟩ := reserve τ (atP (join te et)) Q (atP (join rr rq)) N (atP (join hl ln))
  obtain_dep ⟨L₀,U,V,ll,lt,ux,vy,first,wf⟩ := res.pull_l Z hw dc inv.2.1 m top
    rr te ba reg.isCardinal ⟨ν,vm,low⟩
    lev gap (join rr rq) (join te et) ln ⟨H,join hl ln⟩ commute (fun x hx => got x (sub x hx))
  obtain rfl := inv.2.1.2 _ _ _ lt (join hl ln)
  obtainₛ t,part := ⟪j ↾ L₀⟫ using I
  obtain_dep ⟨D₀,E₀,raw₀⟩ := dj_gap_raw_l Z θ V V t
  exact rows.pull_l Z hw m map.1.1 inv.2.1.1 cut part commute
    (inv.1 L₀ (inv.2.1.1.input_mem_of_pairMember lt)) (ja_value_trans_l (ZF.models_kpi_l Z) ll) te hl vy nn rp gg ww raw₀ (wf part raw₀)

/-- 代表的图只须属于宏后继。把任意下降关系限制到实际使用的函数族 Ξ。 -/
theoremₛ Dj_prepared_d.well_founded_l {Ξ} (sub : M.MemberSubset Ξ Y)
    (raw : Dj_gap_raw_d η X Ξ r D E) : Wf_rel_d D E := by
  obtain_dep ⟨U,V,full⟩ := dj_gap_raw_l Z η Y Y r
  have wf := prep.successor_wf_l C hw wm reg top et rq ln lev gap cut full
  have xy := (ja_step_spec_l (ZF.models_kpi_l Z) gap.step).2.1
  have du : M.MemberSubset D U := by
    intro q qd
    obtain_dep ⟨x,tag⟩ := (raw.domain q).mp qd
    exact (full.domain q).mpr ⟨⟨x.dom,x.image,x.fn,x.pt,x.low,x.move,x.index,sub _ x.member,
      x.graph.mono_target_l xy⟩,tag⟩
  intro A ad ne
  obtain_dep ⟨x,xa,min⟩ := wf A (fun z za => du z (ad z za)) ne
  refine ⟨x,xa,fun y ya edge => min y ya (full.edge.mpr ?_)⟩
  exact ⟨du y (ad y ya),du x (ad x xa),(raw.edge.mp edge).2.2⟩

end YesMetaZFC.SetTheory.InnerModel
