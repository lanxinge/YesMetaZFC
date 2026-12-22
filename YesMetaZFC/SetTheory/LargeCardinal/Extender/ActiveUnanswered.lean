import YesMetaZFC.SetTheory.LargeCardinal.Extender.ActiveDomain
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCollapse

/-! # 真低测试域留下一个一元反例

若测试层严格低于内部后继，则在后继层内可以用临界点编号整个测试层。
将编号送到一元函数空间，再在该空间对角化，得到一份没有回答的合法测试。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}

theoremₛ eg_unary_injection_l (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (dv : M.mem d V) (Dv : M.mem D V) (iv : M.mem i V) (inn : M.mem i n) (sp : Ep_space_d d n D) :
    ∃ g, M.mem g V ∧ M.IsSetInjectionFromTo I g d D := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η : Env M 1 := ⟨fun _ => i,fun _ => V⟩
  have sat y x : φ.denote η y x ↔ Rd_entry_d i x y := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨g,gv,fn,read⟩ := ja_uniform_l Z ob lv dv Dv φ η (fun _ => iv) (by
    intro x xd
    obtainₛ t,h,r := ⟪n ↦ x ∈ d⟫ using I via xd
    exact ⟨t,(sp t).mpr (fn0_of_function_l k h),(sat t x).mpr ((r i x).mpr ⟨inn,rfl⟩)⟩)
  refine ⟨g,gv,fn0_function_l k fn,fun x y t xt yt => ?_⟩
  have unique := (fn0_function_l k ((sp t).mp (fn.bound_l xt).2)).1.2
  exact unique i x y ((sat _ _).mp (read x t xt)) ((sat _ _).mp (read y t yt))

include Z in
/-- 在同一份测试上，所有合法的一元支撑都无法回答。 -/
theoremₛ Eg_domain_d.missing_l (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (vx : M.MemberSubset V X)
    (wv : M.mem W V) (h : Eg_domain_d ω d X H W) :
    ∃ n D x y, Num_d 1 n ∧ Ep_space_d d n D ∧ M.mem x X ∧ M.mem y X ∧
      M.MemberSubset x D ∧ Rd_fun_d .diff D x D y ∧
      ∀ z, M.mem z X → M.IsOrdinal z → ∀ a, Co_inj0_d n z a →
        ¬ Eg_yes_d X H a x ∧ ¬ Eg_yes_d X H a y := by
  have dv := ((ht d).mp db).1
  obtain_dep ⟨i,zero,iw⟩ := hw.1.1
  obtain_dep ⟨n,add,nw⟩ := hw.1.2 i iw
  obtain_dep ⟨D,Dv,sp⟩ := (ja_generated_source_l Z hw lb.1 lv dv).space n nw
  obtain_dep ⟨g,gv,inj⟩ := eg_unary_injection_l Z lb.1 lv dv Dv
    (ja_nat_subset_l Z hw lv dv _ iw) add.predecessor_mem sp
  obtain_dep ⟨T,f,tv,tr,wt,fv,num'⟩ := ja_container_l Z hw lb lv ht db num wv
  obtain_dep ⟨p,pv,code⟩ := ja_comp_inj_l Z lb.1 lv tv dv Dv fv gv num' inj
  obtain_dep ⟨x,xv,xd,out⟩ := ja_diagonal_l Z lb.1 lv tv Dv pv code
  obtain_dep ⟨y,yv,diff⟩ := (ja_value_closed_l K lb.1 lv).1.exists_l k .diff Dv xv Dv
  refine ⟨n,D,x,y,⟨i,zero,add⟩,sp,vx _ xv,vx _ yv,xd,diff,?_⟩
  intro z zx oz a az
  exact not_or.mp (fun yes => out (tr W wt x (((h n nw D sp).2 z zx oz a az x y xd diff).1.mp yes)))

variable (l : M.Models KP) in
set_predicate Eg_total_d / eg_total_m (ω d X H) in M using l,l.1 :=
  ⟪∀ n ∈ ω, ∀ D, Ep_space_d(d,n,D) → ∀ z ∈ X, KP.ord0_sat_l(z) →
    ∀ a, Co_inj0_d(n,z,a) → ∀ x ∈ X, ∀ y, x ⊆ D → rd_graph_sat_l[Rd_sym.diff] (D,x,D,y) →
      (Eg_yes_d(X,H,a,x) ↔ ¬ Eg_yes_d(X,H,a,y))⟫

include Z in
theoremₛ Eg_domain_d.total_iff_l (hw : M.IsOmega ω) (lb : M.IsLimitOrdinal b)
    (lv : InnerModel.Ja_value_d A b V) (ht : Ra_height_d b V)
    (db : M.mem d b) (num : Ra_local_size_d d b V) (agree : Ra_agree_d d V X)
    (cx : Rd_closed_d X) (lr : M.IsLimitOrdinal ρ) (rb : M.MemberSubset ρ b)
    (lw : InnerModel.Ja_value_d A ρ W) (h : Eg_domain_d ω d X H W) :
    Eg_total_d ω d X H ↔ ρ = b := by
  constructor
  · intro full
    rcases KP.ordinal_trichotomy_l k lr.1 lb.1 with eq | lt | gt
    · exact eq
    · have wv := ja_value_mem_l K lt lw lv
      obtain_dep ⟨n,D,x,y,one,sp,xx,_,xd,diff,no⟩ := h.missing_l Z hw lb lv ht db num agree.sub wv
      have nw := num_mem_l Z.1 hw one
      have nx := agree.sub _ (ja_nat_subset_l Z hw lv agree.index _ nw)
      have on' := hw.members_areOrdinals k n nw
      obtainₛ a,inj := ⟪n ↪ n⟫ using I via (show M.MemberSubset n n from fun _ h => h)
      have aa := (co_inj0_iff_l k).mpr inj
      obtain ⟨neg,pos⟩ := no n nx on' a aa
      exact (neg ((full n nw D sp n nx on' a aa x xx y xd diff).mpr pos)).elim
    · exact (KP.mem_irrefl_d k b (rb b gt)).elim
  · rintro rfl
    obtain rfl := ja_value_unique_l K lw lv
    intro n nw D sp z zx oz a inj x xx y xd diff
    obtain ⟨dw,read⟩ := h n nw D sp
    have xw := agree.subset_l k (ja_value_closed_l K lr.1 lw).1 cx dw xx xd
    have ⟨decide,unique⟩ := read z zx oz a inj x y xd diff
    exact ⟨fun yes hit => unique ⟨yes,hit⟩,fun miss => (decide.mpr xw).resolve_right miss⟩

end YesMetaZFC.SetTheory.LargeCardinal
