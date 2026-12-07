import YesMetaZFC.SetTheory.Stationary.FullAntichains
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.Model.Forcing.Truth.Truth

/-! # 全塔低序数成员判定的有界地面表 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal YesMetaZFC.Model.Forcing.Internal
universe u

section Syntax
variable {M : Structure.{u}}

private set_predicate Fsp_yes_d / fsp_yes_m (P R b τ n p) in M :=
  ⟪∃ t, check_sat_l(b,n,t) ∧ mem_force_sat_l(P,R,P,p,t,τ)⟫

private set_predicate Fsp_dec_d / fsp_dec_m (P R b τ n p) in M :=
  ⟪Fsp_yes_d(P,R,b,τ,n,p) ∨
    (∀ q, below_sat_l(P,R,P,q,p) → ¬ Fsp_yes_d(P,R,b,τ,n,q))⟫

private set_predicate Fsp_dec_row_d / fsp_dec_row_m (P R b τ μ n D) in M :=
  ⟪(n ∈ μ → antichain_sat_l(P,R,P,D) ∧ (∀ p ∈ D, Fsp_dec_d(P,R,b,τ,n,p)) ∧
      (∀ p ∈ P, ∃ q ∈ D, cmp_sat_l(P,R,P,p,q))) ∧
    (n ∉ μ → Formula.satisfies_extensionalEq_iff_eq(D,P))⟫

private set_predicate Fsp_read_d / fsp_read_m (P R b τ μ A n p) in M :=
  ⟪n ∈ μ ∧ (∃ D, rd_entry0_sat_l(n,D,A) ∧ p ∈ D) ∧ Fsp_yes_d(P,R,b,τ,n,p)⟫

end Syntax

variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

private theorem fsp_decision_array_l {P R b τ δ μ : M.Domain} (O : Cond_order_d M P R P) :
    ∃ J A, M.IsSetFunctionFromTo I A δ J ∧
      ∀ n D, Rd_entry_d n D A → Fsp_dec_row_d P R b τ μ n D := by
  classical
  have nz p (hp : M.mem p P) : p ≠ P := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp)
  obtain_dep ⟨J,pow⟩ := ZF.exists_powerSet Z P
  let ρ : Env M 5 := ⟨fun i => [μ,τ,b,R,P].get i,fun _ => P⟩
  let φ : BinarySchema 5 := {code := closedₛ (fsp_dec_row_m (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n D : φ.denote ρ n D ↔ Fsp_dec_row_d P R b τ μ n D := readₛ fsp_dec_row_sat_l Z.1 ..
  obtain_dep ⟨A,af,ar⟩ := ZFC.uniformize_formula_l I zC φ ρ (X := δ) (Y := J) (by
    intro n _
    by_cases h : M.mem n μ
    · let ψ : UnarySchema 5 := {code := closedₛ fsp_dec_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
      let η : Env M 5 := ⟨fun i => [n,τ,b,R,P].get i,fun _ => P⟩
      obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z ψ η P
      have ds p : M.mem p D ↔ M.mem p P ∧ Fsp_dec_d P R b τ n p :=
        (sep p).trans (and_congr_right fun _ => readₛ fsp_dec_sat_l Z.1 (η.push p) ..)
      obtain_dep ⟨S,sub,anti,meet⟩ := antichain_subset_l zC O D
      refine ⟨S,(pow S).mpr (fun p hp => (anti.1 p hp).1),(sat n S).mpr
        ⟨fun _ => ⟨anti,fun p hp => ((ds p).mp (sub p hp)).2,?_⟩,fun no => (no h).elim⟩⟩
      intro p hp
      have dense : ∃ q, Below_d M P R P q p ∧ M.mem q D := by
        by_cases h : ∃ q, Below_d M P R P q p ∧ Fsp_yes_d P R b τ n q
        · obtain_dep ⟨q,qp,hq⟩ := h
          exact ⟨q,qp,(ds q).mpr ⟨qp.1,.inl hq⟩⟩
        · exact ⟨p,below_refl_l O hp (nz p hp),(ds p).mpr ⟨hp,.inr fun q hq yes => h ⟨q,hq,yes⟩⟩⟩
      obtain_dep ⟨q,qp,qD⟩ := dense
      obtain_dep ⟨s,sS,r,rq,rs⟩ := meet q qD qp.1 qp.2.1
      exact ⟨s,sS,r,below_trans_l O hp rq qp,rs⟩
    · exact ⟨P,(pow P).mpr (fun _ h => h),(sat n P).mpr ⟨fun no => (h no).elim,fun _ => rfl⟩⟩)
  have row n D (edge : Rd_entry_d n D A) := (sat n D).mp (ar n D edge)
  exact ⟨J,A,af,row⟩

private theorem fsp_dec_truth_l (z : M.Models ZF) {P R b τ : M.Domain} (O : Cond_order_d M P R P)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (gb : G b)
    {e : M.Domain → (extension_l M z P R P G).Domain}
    (checks : ∀ a t, Check_d M b a t → Qval_d M P R P G t (e a))
    {y : (extension_l M z P R P G).Domain} (val : Qval_d M P R P G τ y) (n : M.Domain) :
    let E := extension_l M z P R P G
    (∀ p, G p → Fsp_yes_d P R b τ n p → E.mem (e n) y) ∧
      (∀ p, G p → Neg_d M P R P (Fsp_yes_d P R b τ n) p → ¬ E.mem (e n) y) := by
  let E := extension_l M z P R P G
  obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M z (g.proper b gb).1 n
  let body : Formula 1 2 := .mem (.bound 1) .newest
  have closed : body.FreeClosed := ⟨rfl,rfl⟩
  let ν : Env M 2 := ⟨Fin.cases τ (fun _ => t),fun _ => τ⟩
  let ξ : Env E 2 := ⟨Fin.cases y (fun _ => e n),fun _ => y⟩
  have vals : Env_val_d z ν ξ := by
    intro v
    cases v with
    | bound i => exact Fin.cases val (fun _ => checks n t ct) i
    | free _ => exact val
  have code p : Forces_d M P R P body ν p ↔ Fsp_yes_d P R b τ n p := by
    refine (code_mem_l M z.1 P R P (.bound 1) .newest ν p).trans ⟨fun hp => ⟨t,ct,hp⟩,?_⟩
    rintro ⟨s,cs,hs⟩
    have eq := check_unique_l M z.1 (check_ind_l M z) b n s t cs ct
    subst s
    exact hs
  have yes p (gp : G p) (hp : Fsp_yes_d P R b τ n p) : E.mem (e n) y :=
    (forcing_truth_l O z g body closed ν ξ vals).mp ⟨p,gp,(code p).mpr hp⟩
  have no p (gp : G p) (hp : Neg_d M P R P (Fsp_yes_d P R b τ n) p) : ¬ E.mem (e n) y := by
    have neg : Forces_d M P R P (.neg body) ν p := (code_neg_l M z.1 P R P _ ν p).mpr
      (fun q hq hf => hp q hq ((code q).mp hf))
    exact (forcing_truth_l O z g (.neg body) closed ν ξ vals).mp ⟨p,gp,neg⟩
  exact ⟨yes,no⟩

/-- 实际泛型中的低序数成员关系由一个低秩地面关系和一个低秩条件集决定。 -/
theorem ft_bounded_decisions_l {ω δ V P R μ : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (μδ : M.mem μ δ)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (e a)) (y : (extension_l M Z P R P G).Domain) :
    let E := extension_l M Z P R P G
    ∃ L K, M.mem L V ∧ M.mem K V ∧ ∀ n, M.mem n μ →
      (E.mem (e n) y ↔ ∃ p, M.mem p K ∧ G p ∧ Rd_entry_d n p L) := by
  classical
  let O := ft_order_l Z carrier order
  have ⟨_,_,_,_,reg,_,_,_⟩ := wd
  have lim := reg.isLimitOrdinal
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtain_dep ⟨τ,_,val⟩ := value_name_l y
  obtain_dep ⟨j,checks,_,_⟩ := check_map_l O Z g gb
  have ej : j = e := funext fun a => (gval_check_map_l O Z g gb j checks a (e a)).mp (ground a)
  subst j
  obtain_dep ⟨J,A,af,row⟩ := fsp_decision_array_l (μ := μ) (δ := δ) zC O (b := b) (τ := τ)
  have predense n D (edge : Rd_entry_d n D A) : Ft_predense_d I ω V D := by
    by_cases h : M.mem n μ
    · intro p hp
      obtain_dep ⟨s,sD,r,rp,rs⟩ := ((row n D edge).1 h).2.2 p ((carrier p).mpr hp)
      exact_pack ⟨s,sD,(carrier s).mp ((order r s).mp rs).2.1,r,(carrier r).mp rp.1,
        ((order r p).mp rp.2.2).2.2,((order r s).mp rs).2.2⟩
    · exact ((row n D edge).2 h).symm ▸ ft_predense_carrier_l I carrier
  obtain_dep ⟨κ,K,c,κδ,μκ,rK,gc,bound⟩ := ft_generic_antichains_l zC hw wd rank carrier order g gb μδ af predense
    (fun n D h e => ((row n D e).1 h).1)
  have kV := ZF.v_mem_l I Z rK rank κδ
  have nk {n} (h : M.mem n μ) : M.mem n K := ZF.v_ordinal_mem_l I Z rK ((v_ordinal_l I rK).transitive μ μκ n h)
  have meets n D (h : M.mem n μ) (edge : Rd_entry_d n D A) : ∃ p, M.mem p D ∧ G p := by
    let σ : Env M 2 := ⟨Fin.cases D (fun _ => R),fun _ => R⟩
    let ψ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
    have ds q : ψ.denote σ q ↔ ∃ p, M.mem p D ∧ Entry_d M q p R := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨q,gq,p,hp,qp⟩ := generic_pick_l Z g ⟨2,ψ,σ,ds⟩ gb (by
      intro r hr
      obtain_dep ⟨p,hp,s,hs,sp⟩ := ((row n D edge).1 h).2.2 r hr.1
      exact ⟨s,hs,p,hp,sp⟩)
    exact ⟨p,hp,g.upward q p gq (((row n D edge).1 h).1.1 p hp).1 qp⟩
  let σ : Env M 6 := ⟨fun i => [A,μ,τ,b,R,P].get i,fun _ => P⟩
  let ψ : BinarySchema 6 := {code := closedₛ (fsp_read_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read n p : ψ.denote σ n p ↔ Fsp_read_d P R b τ μ A n p := readₛ fsp_read_sat_l Z.1 ..
  obtain_dep ⟨L,rel,edge⟩ := ZF.exists_setRelationOn_of_denote Z I ψ σ K
  have lV := v_relation_mem_l I rank lim kV (F := L) (fun p hp => by
    obtain_dep ⟨a,b,pair⟩ := rel.1 p hp
    obtain_dep ⟨ha,hb⟩ := rel.2 a b ⟨p,pair,hp⟩
    exact ⟨a,ha,b,hb,pair⟩)
  refine ⟨L,K,lV,kV,fun n h => ?_⟩
  obtain_dep ⟨yes,no⟩ := fsp_dec_truth_l Z O g gb checks val n
  constructor
  · intro hn
    obtain_dep ⟨D,_,nd⟩ := af.2.2 n (lim.1.transitive μ μδ n h)
    obtain_dep ⟨p,pD,gp⟩ := meets n D h nd
    obtain_dep ⟨q,gq,qc,qp⟩ := g.directed c p gc gp
    have hq := g.proper q gq
    have pk := bound n D p h nd pD ⟨q,⟨hq.1,hq.2,qc⟩,qp⟩
    have pos := (((row n D nd).1 h).2.1 p pD).resolve_right (fun hp => no p gp hp hn)
    exact ⟨p,pk,gp,(edge n p).mpr ⟨nk h,pk,(read n p).mpr ⟨h,⟨D,nd,pD⟩,pos⟩⟩⟩
  · rintro ⟨p,_,gp,np⟩
    exact yes p gp ((read n p).mp ((edge n p).mp np).2.2).2.2

end YesMetaZFC.SetTheory.Stationary
