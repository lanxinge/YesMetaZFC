import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableEnumeration

/-! # 后继没有可数共尾列时，一张旧图就能覆盖任意可数批参数

对每个参数取能够界住某个成功阶段的最小序数。若没有一站覆盖整批参数，
这些最小界必共尾。取最小界无需对各个参数另行选择成功站。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private set_predicate Rdg_bound_d / rdg_bound_m (d b B x v) in M :=
  ⟪∃ h ∈ B, (∃ i ∈ d, rd_entry0_sat_l(i,x,h)) ∧ ∀ t ∈ d, ∀ y ∈ b,
    rd_entry0_sat_l(t,y,h) → y ∈ v⟫

variable (hw : M.IsOmega ω) (ld : M.IsLimitOrdinal d) (lb : M.IsLimitOrdinal b)
    (lv : Ja_value_d A b V) (ht : Ra_height_d b V) (db : M.mem d b)
    (num : Ra_local_size_d d b V) (cut : Ra_power_cut_d A b V d β X)
include Z hw ld lb lv ht db num cut

theoremₛ Ra_generated_d.countable_bound_l (rv : M.mem r V) (gen : Ra_generated_d k ω A X r p)
    (cf : ¬ M.IsCofinality I ω b) (sub : M.MemberSubset E X) (size : M.CardinalLessOrEqual I E ω) :
    ∃ h, M.mem h X ∧ Fn0_d d X h ∧ ∀ x, M.mem x E → ∃ i, Rd_entry_d i x h := by
  obtain_dep ⟨B,chain,all⟩ := gen.enumeration_l Z hw lb lv ht db num cut rv
  have total x (xe : M.mem x E) : ∃ v, M.mem v b ∧ Rdg_bound_d d b B x v := by
    obtain_dep ⟨h,hb,i,id',ix⟩ := all x (sub x xe)
    obtain ⟨hx,fn⟩ := chain.graph h hb
    obtain_dep ⟨v,vb,bd⟩ := cut.bounded_l Z hw ld lb.1 lv lb ht db num hx fn
    exact ⟨v,vb,h,hb,⟨i,id',ix⟩,fun t td y yb => bd t y td yb⟩
  obtainₛ F,fn,read := ⟪x ∈ E ↦ v ∈ b | v ∈ b ∧ Rdg_bound_d(d,b,B,x,v) ∧
    ∀ z ∈ v, ¬ Rdg_bound_d(d,b,B,x,z)⟫ using I
  case total =>
    intro x xe
    obtainₛ P,pick := ⟪v ∈ b | Rdg_bound_d(d,b,B,x,v)⟫
    obtain_dep ⟨u,ok⟩ := total x xe
    obtain_dep ⟨v,vp,min⟩ := KP.mem_minimal_exists_d k ⟨u,(pick u).mpr ok⟩
    obtain ⟨vb,good⟩ := (pick v).mp vp
    have least z (zv : M.mem z v) (bad : Rdg_bound_d d b B x z) :=
      min z ((pick z).mpr ⟨lb.1.transitive v vb z zv,bad⟩) zv
    exact ⟨v,vb,good,least⟩
  case unique =>
    rintro x _ v w ⟨vb,good,least⟩ ⟨wb,yes,first⟩
    rcases lb.1.compare_eq_l Z.1 vb wb with eq | vw | wv
    · exact eq
    · exact (first v vw good).elim
    · exact (least w wv yes).elim
  obtainₛ T,ran := ⟪ranₛ(F)⟫ via fn
  have tb : M.MemberSubset T b := fun t h => ((ran t).mp h).elim fun _ e => fn.output_mem_of_pairMember e
  have bd : ∃ v, M.mem v b ∧ ∀ t, M.mem t T → ¬ M.mem v t := by
    apply Classical.byContradiction
    intro no
    refine cf ((ZF.cf_omega_countable_l I Z hw).mpr
      ⟨T,⟨lb,tb,fun v => ⟨fun vb => ?_,fun ⟨t,ht,vt⟩ => lb.1.transitive t (tb t ht) _ vt⟩⟩,
        ZF.range_size_l I Z (hw.isOrdinal k) size fn ran⟩)
    exact Classical.byContradiction fun bad => no ⟨v,vb,fun t ht vt => bad ⟨t,ht,vt⟩⟩
  obtain_dep ⟨v,vb,bound⟩ := bd
  obtain_dep ⟨g,gb,t,td,z,zb,tz,vz⟩ := chain.cofinal v vb
  obtain ⟨gx,part⟩ := chain.graph g gb
  have dx := (cut.agree_l Z hw lb lv ht db num).sub _ ((ht _).mp db).1
  obtain_dep ⟨h,hx,fh,complete⟩ := ja_complete_l Z cut.ordinal cut.level dx gx part
  refine ⟨h,hx,fh,fun x xe => ?_⟩
  obtain_dep ⟨u,ub,xu⟩ := fn.2.2 x xe
  obtain_dep ⟨_,_,⟨j,jb,⟨i,id',ix⟩,low⟩,_⟩ := (read x u).mp xu
  have jg := (chain.compare j g jb gb).resolve_right fun gj =>
    bound u ((ran u).mpr ⟨x,xu⟩) ((lb.1.mem ub).transitive z
      (low t td z zb (tz.imp fun _ h => ⟨h.1,gj _ h.2⟩)) _ vz)
  exact ⟨i,complete i id' x (sub _ xe) (ix.imp fun _ h => ⟨h.1,jg _ h.2⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
