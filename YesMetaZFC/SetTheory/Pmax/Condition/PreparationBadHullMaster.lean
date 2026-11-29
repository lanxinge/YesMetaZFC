import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadHullRecovery
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMasterPool
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationPrefixForce

/-! # 反例主条件同时力迫原壳的坏性与命中见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 较长坍缩中的同一个主条件固定两个原关系：首段名字池属于坏壳目录，
    壳的地面迹属于对应的原阵列名称。 -/
theorem co_lcoll_bad_master_l {ω κ δ γ ζ Λ B R C S L Q P J b c μ s ν σ τ r q V K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (δγ : M.MemberSubset δ γ) (γζ : M.MemberSubset γ ζ) (ζΛ : M.MemberSubset ζ Λ)
    (early : Lcoll_d I ω κ δ B R) (middle : Lcoll_d I ω κ γ C S)
    (bounded : Lcoll_d I ω κ ζ L Q) (whole : Lcoll_d I ω κ Λ P J)
    (empty : ∀ x, ¬ M.mem x b) (check : Check_d M b κ c)
    (nμ : Ng_name_d M B V μ) (ns : Name_d M B s)
    (nν : Name_d M C ν) (nσ : Name_d M C σ) (nτ : Name_d M L τ) (rC : M.mem r C)
    (proj : Forces_d M C S C co_bad_proj_m (co_bad_proj_env_l c μ s ν σ) r)
    (qr : Below_d M L Q L q r)
    (hit : Forces_d M L Q L (ns_inter_stat_m (.bound 0) (.bound 1) (.bound 2) : Formula 1 3)
      ⟨Fin.cases c (Fin.cases σ (fun _ => τ)),fun _ => L⟩ q)
    (κK : M.MemberSubset κ K) (PK : M.MemberSubset P K) (VK : M.MemberSubset V K)
    {G : M.Domain → Prop} (g : Generic_d M P J P G) (qg : G q) (bg : G b)
    (e : M.Domain → (extension_l M Z P J P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P J P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a t, Check_d M b a t → Qval_d M P J P G t (e a))
    {C₀ : (extension_l M Z P J P G).Domain}
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g)))
      (e ω) (e K) C₀) :
    ∃ α X X₀ A p₂ p₀ μ₀ a, M.mem α κ ∧ M.MemberSubset X K ∧ M.CardinalLessOrEqual I X ω ∧
      (extension_l M Z P J P G).mem (e X) C₀ ∧ M.mem q X ∧
      (∀ β, M.mem β κ → (M.mem β X ↔ M.mem β α)) ∧
      (∀ x, M.mem x X₀ ↔ M.mem x X ∧ M.mem x V) ∧ M.CardinalLessOrEqual I X₀ ω ∧
      (∀ p, M.mem p A ↔ M.mem p X ∧ G p) ∧ M.CardinalLessOrEqual I A ω ∧
      Below_d M P J P p₂ q ∧ Mstr_d M P J P X p₂ ∧
      (∀ p, M.mem p A → Below_d M P J P p₂ p) ∧
      Ng_name_d M B X₀ μ₀ ∧ Check_d M b α a ∧
      Mem_force_d M P J P p₂ μ₀ s ∧ Mem_force_d M P J P p₂ a τ ∧
      M.mem p₀ B ∧ Co_lcoll_prefix_d δ p₂ p₀ ∧ Mem_force_d M B R B p₀ μ₀ s := by
  let O := (lcoll_on_order_l Z whole).1
  let E := extension_l M Z P J P G
  let K₀ := ZF.modelsKP Z
  have inC := lcoll_on_sub_l K₀ δγ early middle
  obtain ⟨H,D,f,T,Y,U,vH,vD,_,_,vY,pr,stat,sT,sY⟩ :=
    co_lcoll_bad_proj_over_l CM hw hκ γζ ζΛ middle bounded whole empty check
      (inC.2.2.2.2 μ nμ.1) (inC.2.2.2.2 s ns) nν nσ nτ rC proj qr hit g qg bg e ev
  obtain ⟨_,b₀,eb,b₀B,_⟩ := lcoll_on_order_l Z early
  have bB : M.mem b B := (Z.1.eq_of_same_members b₀ b
    (fun x => ⟨fun h => (eb x h).elim,fun h => (empty x h).elim⟩)) ▸ b₀B
  have δΛ : M.MemberSubset δ Λ := fun x hx => ζΛ x (γζ x (δγ x hx))
  obtain ⟨α,X,X₀,A,Bad,ακ,αY,bD,xK,xsmall,xC,qX,tr,read₀,small₀,pool,readA,smallA,master⟩ :=
    co_lcoll_master_bad_pool_l CM hw hκ δΛ early whole bB κK PK VK g bg qg e ei ef ev nμ vH pr stat sT sY club
  obtain ⟨μ₀,nμ₀⟩ := ng_name_exists_l M Z B X₀
  have nt := (lcoll_on_sub_l K₀ δΛ early whole).2.2.2.2 μ₀ nμ₀.1
  obtain ⟨Z₀,vZ₀⟩ := name_value_l (R := J) (z := P) (U := G) nt
  have eq : Z₀ = Bad := (preserves_zf_l O Z g).1.eq_of_same_members _ _ fun x =>
    (co_lcoll_pool_val_l CM O g bB bg nμ₀ vZ₀ x).trans (pool x).symm
  have vBad : Qval_d M P J P G μ₀ Bad := eq ▸ vZ₀
  obtain ⟨a,ha,_,_⟩ := zf_check_l M Z (g.proper b bg).1 α
  have va := ev α a ha
  let φ : Formula 1 4 := .conj (.mem (.bound 0) (.bound 1)) (.mem (.bound 2) (.bound 3))
  have closed : φ.FreeClosed := ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  let ρ : Env M 4 := ⟨Fin.cases μ₀ (Fin.cases s (Fin.cases a (fun _ => τ))),fun _ => μ₀⟩
  let ξ : Env E 4 := ⟨Fin.cases Bad (Fin.cases D (Fin.cases (e α) (fun _ => Y))),fun _ => Bad⟩
  have vals : ∀ i, Qval_d M P J P G (ρ.bound i) (ξ.bound i) :=
    Fin.cases vBad (Fin.cases vD (Fin.cases va (fun _ => vY)))
  have sat : Formula.satisfies ξ φ := (Formula.satisfies_conj_iff ..).mpr
    ⟨(Formula.satisfies_mem_iff ..).mpr bD,(Formula.satisfies_mem_iff ..).mpr αY⟩
  obtain ⟨p,pg,force⟩ := (forcing_closed_truth_l Z O g φ closed ρ ξ vals).mpr sat
  obtain ⟨p₂,p₂p,p₂q,pm,lower⟩ := master p pg
  have names : ∀ t : Term 4, Name_d M P (t.eval ρ) := fun t => by
    cases t with
    | free _ => exact nt
    | bound i => exact Fin.cases nt (Fin.cases (qval_name_l vD)
        (Fin.cases (qval_name_l va) (fun _ => qval_name_l vY))) i
  have fv := (forces_regular_l O Z φ ρ names).1 p p₂ (g.proper p pg).1 p₂p force
  obtain ⟨m,n⟩ := (forces_conj_l (.mem (.bound 0) (.bound 1)) (.mem (.bound 2) (.bound 3)) ρ p₂).mp fv
  have m₂ : Mem_force_d M P J P p₂ μ₀ s := (forces_mem_l Z.1 (.bound 0) (.bound 1) ρ p₂).mp m
  obtain ⟨p₀,p₀B,cut,force₀⟩ := co_lcoll_prefix_mem_l CM hw hκ δΛ early whole p₂q.1 nμ₀.1 ns m₂
  exact ⟨α,X,X₀,A,p₂,p₀,μ₀,a,ακ,xK,xsmall,xC,qX,tr,read₀,small₀,readA,smallA,p₂q,pm,lower,nμ₀,ha,m₂,
    (forces_mem_l Z.1 (.bound 2) (.bound 3) ρ p₂).mp n,p₀B,cut,force₀⟩

end YesMetaZFC.SetTheory.Pmax
