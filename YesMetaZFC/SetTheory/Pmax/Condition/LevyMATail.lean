import YesMetaZFC.SetTheory.Pmax.Prep.LevyCardinals
import YesMetaZFC.SetTheory.Pmax.Prep.MAPrepRel
import YesMetaZFC.Model.Forcing.Reflection.Criterion
import YesMetaZFC.Model.Forcing.TwoStep.Top

/-! # 从原 Levy 地面选择具体 MA 尾项的名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Co_levy_data_d / co_levy_data_m (v:11) in M using I₀, (Extensional M) :=
  ⟪Formula.satisfies_isOmega_iff(v[0]) ∧ Hartogs_d(v[1],v[0]) ∧ v[0] ∈ v[2] ∧ v[1] ∈ v[2] ∧
    Formula.satisfies_isRegularCardinal_iff(v[2]) ∧ Formula.satisfies_isStrongLimitCardinal_iff(v[2]) ∧
    V_d(v[2],v[3]) ∧ lcoll_on_sat_l(v[0],v[1],v[2],v[4],v[5]) ∧ (∀ y, ¬ y ∈ v[6]) ∧
    Check_d(v[6],v[0],v[7]) ∧ Check_d(v[6],v[1],v[8]) ∧ Check_d(v[6],v[2],v[9]) ∧ Check_d(v[6],v[6],v[10])⟫

end

private def ma_tail_ord_slots_l : Fin 2 → Term 5 := Fin.cases (.bound 3) (fun _ => .bound 0)
private def ma_tail_top_slots_l : Fin 3 → Term 5 :=
  Fin.cases (.bound 4) (Fin.cases (.bound 3) (fun _ => .bound 0))

/-- 最大值原理在同一个名称上装配 MA 呈示、预序、c.c.c. 与检查空集顶条件。 -/
def co_ma_tail_s : UnarySchema 4 where
  code := closedₛ[by
    have ord : ∀ i, (ma_tail_ord_slots_l i).freeSupport = [] := Fin.cases rfl (fun _ => rfl)
    have top : ∀ i, (ma_tail_top_slots_l i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl))
    exact ⟨ma_prep_rel_closed_l _ _ _ _ rfl rfl rfl rfl,
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ ord _).mpr (preord_m_freeClosed _ _ rfl rfl),
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ ord _).mpr (ccc_exists_m_freeClosed _ _ rfl rfl),
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ top _).mpr (top_m_freeClosed _ _ _ rfl rfl rfl)⟩] .conj (ma_prep_rel_m (.bound 1) (.bound 2) (.bound 3) .newest)
    (.conj ((preord_m .newest (.bound 1)).bind ma_tail_ord_slots_l)
      (.conj ((ccc_exists_m .newest (.bound 1)).bind ma_tail_ord_slots_l)
        ((top_m (.bound 1) (.bound 2) .newest).bind ma_tail_top_slots_l)))

/-- 检查名环境依次记录 ω、ω₁、η 与地面空集。 -/
def co_ma_tail_env_l (w k a t : M.Domain) : Env M 4 :=
  ⟨Fin.cases w (Fin.cases k (Fin.cases a (fun _ => t))),fun _ => t⟩

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- Coll(ω₁,<η) 在原地面有一个实际名称，表示 §7.6 的整个尾项。
    同一顶条件强迫该名称实现四项性质。 -/
theorem co_levy_ma_tail_name_l {ω κ η V B R b : M.Domain} (hw : M.IsOmega ω)
    (wη : M.mem ω η) (hκ : M.IsHartogsNumber I κ ω) (κη : M.mem κ η)
    (reg : M.IsRegularCardinal I η) (strong : M.IsStrongLimitCardinal I η)
    (rank : V_d I η V) (coll : Lcoll_d I ω κ η B R)
    (O : Cond_order_d M B R B) (bB : M.mem b B) (empty : ∀ x, ¬ M.mem x b) :
    ∃ w k a t T, Check_d M b ω w ∧ Check_d M b κ k ∧ Check_d M b η a ∧ Check_d M b b t ∧
      Name_d M B a ∧ Name_d M B t ∧ Name_d M B T ∧
      Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b := by
  obtain ⟨w,cw,nw,_⟩ := zf_check_l M Z bB ω
  obtain ⟨k,ck,nk,_⟩ := zf_check_l M Z bB κ
  obtain ⟨a,ca,na,_⟩ := zf_check_l M Z bB η
  obtain ⟨t,ct,nt,_⟩ := zf_check_l M Z bB b
  let ρ : Env M 11 := ⟨fun i => [ω,κ,η,V,B,R,b,w,k,a,t].get i,fun _ => t⟩
  let u : Fin 11 → Term 11 := .bound
  let α := co_levy_data_m u
  let φ : Formula 1 4 := .existsE co_ma_tail_s.code.erase
  let names : Fin 4 → Term 11 := Fin.cases (.bound 7) (Fin.cases (.bound 8)
    (Fin.cases (.bound 9) (fun _ => .bound 10)))
  have free : ∀ i, (names i).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have input : Formula.satisfies ρ α := (co_levy_data_sat_l I Z.1 ρ u).mpr
    ⟨hw,hκ,wη,κη,reg,strong,rank,coll,empty,cw,ck,ca,ct⟩
  have valid (N : Structure.{u}) (CN : N.Models ZFC) (ZN : N.Models ZF) (σ : Env N 11)
      (O : Cond_order_d N (σ.bound 4) (σ.bound 5) (σ.bound 4)) (data : Formula.satisfies σ α)
      {G : N.Domain → Prop} (g : Generic_d N (σ.bound 4) (σ.bound 5) (σ.bound 4) G) (bg : G (σ.bound 6))
      (ξ : Env (extension_l N ZN (σ.bound 4) (σ.bound 5) (σ.bound 4) G) 4)
      (vx : ∀ i, Qval_d N (σ.bound 4) (σ.bound 5) (σ.bound 4) G ((names i).eval σ) (ξ.bound i)) :
      Formula.satisfies ξ φ := by
    let In := kp_pair_l (ZF.modelsKP ZN)
    obtain ⟨hw,hκ,wη,κη,reg,strong,rank,coll,empty,cw,ck,ca,ct⟩ := (co_levy_data_sat_l In CN.1 σ u).mp data
    let E := extension_l N ZN (σ.bound 4) (σ.bound 5) (σ.bound 4) G
    obtain ⟨e,ev,ef,ei⟩ := check_map_l O ZN g bg
    have close := (lcoll_on_closed_l CN hw coll).1
    obtain ⟨CE,wE,kE,_,aE,power,_⟩ := lcoll_cardinals_l CN hw wη hκ κη reg strong rank coll O close g bg e ei ef ev
    let zE := ZFC.models_zf_l CE
    let IE := kp_pair_l (ZF.modelsKP zE)
    obtain ⟨P,hP⟩ := ZF.exists_powerSet zE (e (σ.bound 1))
    obtain ⟨T,hT⟩ := ma_prep_rel_exists_l CE wE kE aE hP (power P hP)
    obtain ⟨O₁,_,ccc,top,_⟩ := ma_prep_rel_forcing_l CE wE kE aE hT
    have xw : ξ.bound 0 = e (σ.bound 0) := qval_unique_l (vx 0) (ev _ _ cw)
    have xk : ξ.bound 1 = e (σ.bound 1) := qval_unique_l (vx 1) (ev _ _ ck)
    have xa : ξ.bound 2 = e (σ.bound 2) := qval_unique_l (vx 2) (ev _ _ ca)
    have xt : ξ.bound 3 = e (σ.bound 6) := qval_unique_l (vx 3) (ev _ _ ct)
    have eb (x : E.Domain) : ¬ E.mem x (e (σ.bound 6)) := fun h =>
      ((ef _ _).mp h).elim (fun y hy => empty y hy.1)
    have top₀ : Top_d (e (σ.bound 2)) T (e (σ.bound 6)) := by
      have kη : E.mem (e (σ.bound 1)) (e (σ.bound 2)) := (ef _ _).mpr ⟨σ.bound 1,κη,rfl⟩
      obtain ⟨r,re,ra,_⟩ := top _ kη
      have eq := CE.1.eq_of_same_members r (e (σ.bound 6)) (fun x => iff_of_false (re x) (eb x))
      exact ⟨eq ▸ ra,fun p hp => by
        obtain ⟨q,qe,_,pq⟩ := top p hp
        exact (CE.1.eq_of_same_members q (e (σ.bound 6)) (fun x => iff_of_false (qe x) (eb x))) ▸ pq⟩
    refine (Formula.satisfies_exists_iff ξ _).mpr ⟨T,?_⟩
    simp only [co_ma_tail_s, schema_read]
    apply (Formula.satisfies_conj_iff ..).mpr
    refine ⟨?_,(Formula.satisfies_conj_iff ..).mpr ⟨?_,(Formula.satisfies_conj_iff ..).mpr ⟨?_,?_⟩⟩⟩
    · apply (ma_prep_rel_sat_l IE CE.1 (ξ.push T) _ _ _ _).mpr
      change Ma_prep_rel_d IE (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) T
      rw [xw,xk,xa]
      exact hT
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (preord_sat_l CE.1 _ _ _).mpr
      change Preord_d E (ξ.bound 2) T
      rw [xa]
      exact ⟨O₁.refl,O₁.trans⟩
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (ccc_exists_sat_l IE CE.1 _ _ _).mpr
      change ∃ ν, E.IsOmega ν ∧ Ccc_d E IE ν (ξ.bound 2) T (ξ.bound 2)
      rw [xa]
      exact ⟨e (σ.bound 0),wE,ccc⟩
    · apply (Formula.satisfies_bind _ _ _).mpr
      apply (top_sat_l CE.1 _ _ _ _).mpr
      change Top_d (ξ.bound 2) T (ξ.bound 3)
      rw [xa,xt]
      exact top₀
  let ζ := co_ma_tail_env_l w k a t
  have nn : ∀ i, Name_d M B (ζ.bound i) := Fin.cases nw (Fin.cases nk (Fin.cases na (fun _ => nt)))
  have bz : b ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ bB)
  have env_eq : (⟨fun i => (names i).eval ρ,ρ.free⟩ : Env M 4) = ζ := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))),rfl⟩
  have ns (i) : Name_d M B ((names i).eval ρ) :=
    congrArg (fun (η : Env M 4) => Name_d M B (η.bound i)) env_eq ▸ nn i
  have ex := forces_of_countable_generics_l (Γ := ZFC) φ co_ma_tail_s.code.closed α
    (co_levy_data_m_freeClosed u (fun _ => rfl)) names (.bound 4) (.bound 5) (.bound 4) (.bound 6)
    free rfl rfl rfl rfl (fun N ZN CN _ σ O _ _ _ data G g bg ξ vx => valid N CN ZN σ O data g bg ξ vx)
    Z CM ρ O ns bB bz input
  have ex' : Forces_d M B R B (.existsE co_ma_tail_s.code.erase) ζ b := env_eq ▸ ex
  obtain ⟨T,nT,_,spec⟩ := maximum_l O CM co_ma_tail_s ζ nn
  exact ⟨w,k,a,t,T,cw,ck,ca,ct,na,nt,nT,(spec b bB bz).mp ex'⟩

/-- 同一个尾项的预序、链条件及顶条件，取二步构造直接使用的参数顺序。 -/
theorem co_ma_tail_structure_l {B R b w k a t T : M.Domain} (hE : Extensional M)
    (h : Forces_d M B R B co_ma_tail_s.code.erase ((co_ma_tail_env_l w k a t).push T) b) :
    Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M a T) b ∧
    Forces_d M B R B (ccc_exists_m .newest (.bound 1)) (ord_env_l M a T) b ∧
    Forces_d M B R B (top_m (.bound 1) (.bound 2) .newest) (top_env_l a T t) b := by
  simp only [co_ma_tail_s, schema_read] at h
  have hs := (forces_conj_l _ _ _ b).mp h
  have hp := (forces_conj_l _ _ _ b).mp hs.2
  have ht := (forces_conj_l _ _ _ b).mp hp.2
  exact ⟨(forces_env_l hE _ (preord_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) b).mp
      ((forces_bind_l hE _ _ _ b).mp hp.1),
    (forces_env_l hE _ (ccc_exists_m_freeClosed _ _ rfl rfl) _ _ (Fin.cases rfl (fun _ => rfl)) b).mp
      ((forces_bind_l hE _ _ _ b).mp ht.1),
    (forces_env_l hE _ (top_m_freeClosed _ _ _ rfl rfl rfl) _ _ (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) b).mp
      ((forces_bind_l hE _ _ _ b).mp ht.2)⟩

end YesMetaZFC.SetTheory.Pmax
