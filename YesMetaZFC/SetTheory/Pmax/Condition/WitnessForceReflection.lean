import YesMetaZFC.SetTheory.Pmax.Condition.WitnessElementary
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessForceTruth
import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.TwoStep.Basic

/-! # 用可数初等反射从原力迫句取得地面的有限见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
open Definitional.Project.FirstOrderSemantics
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_w_forcing_input_d / co_w_forcing_input_m (a:25 η β) in M using K, K.1, (kp_pair_l K) :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ hartogs_sat_l(a[1] ,a[0] ) ∧
    (∀ y, ¬ y ∈ a[4] ) ∧ a[6] ∈ a[7] ∧
    Formula.satisfies_isCartesianProduct_iff(a[13] ,a[0] ,a[0] ) ∧
    Formula.satisfies_isCartesianProduct_iff(a[14] ,a[0] ,a[13] ) ∧ Scode_d(a[0] ,a[15] ) ∧
    cond_order_sat_l(a[16] ,a[17] ,a[16] ) ∧ a[18] ∈ a[16] ∧ v_sat_l(η,a[19] ) ∧
    a[16] ∈ a[19] ∧ a[17] ∈ a[19] ∧ Formula.satisfies_isOrdinal_iff(β) ∧
    Formula.satisfies_isPowerSet_iff(a[20] ,a[0] ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(a[20] ,a[21] ) ∧ a[21] ∈ β ∧
    Formula.satisfies_isCartesianProduct_iff(a[22] ,a[0] ,a[16] ) ∧ Formula.satisfies_isPowerSet_iff(a[23] ,a[22] ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(a[23] ,a[24] ) ∧ a[24] ∈ β⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 在含指定旧坐标的可数初等子结构中构造小泛型，再将 W3 的有限句反射回母模型。 -/
theorem co_witness_forced_reflect_l {ω Ω Λ A z p x S L C B R b V W τ Y W' ρ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (pair : M.IsCartesianProduct I S ω ω) (letters : M.IsCartesianProduct I L ω S) (codes : Scode_d I ω C)
    (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (t : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,d.Q,d.F,d.Tpos].get i) (t i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨t,fun _ => B⟩ b) :
    Kh_truth_d A (Hmem_d I Ω) (co_witness_reflect_m ψ)
      (co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C) := by
  let a : Fin 25 → M.Domain := fun i => [ω,Ω,Λ,A,z,p,x,P.D,P.c,P.R,P.k.val,P.J.val,P.a.val,S,L,C,B,R,b,V,W,τ,Y,W',ρ].get i
  let args : Fin 49 → M.Domain := Fin.addCases (motive := fun _ => M.Domain)
    (Fin.addCases (motive := fun _ => M.Domain) a (d.fields_l CM)) t
  obtain ⟨D,hD,own,ext,f,onto⟩ := countable_parameters_l M CM.1 args
  let N := reduct D.structure_m
  let e : N.Domain → M.Domain := Subtype.val
  let CN : N.Models ZFC := (submodel_models_l D hD Z.1 ZFC).mpr CM
  let ZN := ZFC.models_zf_l CN
  let KN := ZF.modelsKP ZN
  let J := kp_pair_l KN
  have elem {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ξ : Env N n) :
      Formula.satisfies ξ φ ↔ Formula.satisfies (image_env_l e ξ) φ :=
    submodel_formula_l D hD Z.1 ext φ fc ξ
  have wfN : WellFounded N.mem := Subrelation.wf (fun h => h) (InvImage.wf e wf)
  let a' (i : Fin 25) : N.Domain := ⟨a i,by
    simpa only [args,Fin.addCases_left] using own ((i.castAdd 20).castAdd 4)⟩
  let v (i : Fin 20) : N.Domain := ⟨d.fields_l CM i,by
    simpa only [args,Fin.addCases_left,Fin.addCases_right] using own ((i.natAdd 25).castAdd 4)⟩
  let t' (i : Fin 4) : N.Domain := ⟨t i,by simpa only [args,Fin.addCases_right] using own (i.natAdd 45)⟩
  obtain ⟨d',fields⟩ := co_family_budget_pull_l CM CN e (@elem) (ω := a' 0) (Ω := a' 1)
    (Λ := a' 2) (A := a' 3) d v (fun _ => rfl)
  have ηeq : d'.η = v 0 := congrFun fields 0
  have βeq : d'.β = v 2 := congrFun fields 2
  have qeq : d'.Q = v 9 := congrFun fields 9
  have feq : d'.F = v 10 := congrFun fields 10
  have teq : d'.Tpos = v 13 := congrFun fields 13
  let ζ : Env N 27 := ⟨Fin.cases d'.η (Fin.cases d'.β a'),fun _ => a' 0⟩
  let k (i : Fin 25) : Term 27 := .bound i.succ.succ
  let α := co_w_forcing_input_m k (.bound 0) (.bound 1)
  have inM : Co_w_forcing_input_d K a (e d'.η) (e d'.β) := by
    rw [show e d'.η = d.η from congrArg e ηeq,show e d'.β = d.β from congrArg e βeq]
    exact ⟨hw,hΩ,zero,xP,pair,letters,codes,O,hb,rank,bV,rV,oβ,pow,size,τβ,prod,pow',size',ρβ⟩
  have evalN (i : Fin 25) : (k i).eval ζ = a' i := by
    change Fin.cases d'.η (Fin.cases d'.β a') i.succ.succ = a' i
    simp only [Fin.cases_succ]
  have evalM : (fun i => (k i).eval (image_env_l e ζ)) = a :=
    funext fun i => (congrArg e (evalN i)).trans rfl
  have sat := (co_w_forcing_input_sat_l K (image_env_l e ζ) k (.bound 0) (.bound 1)).mpr (evalM.symm ▸ inM)
  have inN : Co_w_forcing_input_d KN a' d'.η d'.β := by
    have h : Co_w_forcing_input_d KN (fun i => (k i).eval ζ) d'.η d'.β :=
      (co_w_forcing_input_sat_l KN ζ k (.bound 0) (.bound 1)).mp
        ((elem α (co_w_forcing_input_m_freeClosed _ _ _ (fun _ => rfl) rfl rfl) ζ).mpr sat)
    rwa [funext evalN] at h
  obtain ⟨hwN,hΩN,zeroN,xDN,pairN,lettersN,codesN,ON,hbN,rankN,bVN,rVN,oβN,powN,sizeN,τβN,
    prodN,powN',sizeN',ρβN⟩ := inN
  obtain ⟨G,gen,gb⟩ := internal_generic_l ON f onto hbN (fun eq => KP.mem_irrefl_d KN (a' 16) (eq ▸ hbN))
  obtain ⟨P',de,ce,re,ke,je,ae⟩ := co_witness_root_pull_l CM CN e (@elem) (p := a' 5) (x := a' 6) (D := a' 7)
    (c := a' 8) (R := a' 9) (κ := a' 10) (J₀ := a' 11) (a := a' 12)
    (P := a' 13) (L := a' 14) (C := a' 15) wf wfN hw hwN hΩ hΩN
    zero zeroN (A := a' 3) P xP rfl rfl rfl rfl rfl rfl pair letters codes pairN lettersN codesN
  let s : Fin 4 → N.Domain := fun i => [a' 0,d'.Q,d'.F,d'.Tpos].get i
  have se (i : Fin 4) : e (s i) = [ω,d.Q,d.F,d.Tpos].get i :=
    Fin.cases rfl (Fin.cases (congrArg e qeq) (Fin.cases (congrArg e feq) (Fin.cases (congrArg e teq) fun j => j.elim0))) i
  have namesN i : Check_d N (a' 18) (s i) (t' i) := by
    let ξ : Env N 3 := ⟨fun j => [a' 18,s i,t' i].get j,fun _ => a' 16⟩
    apply (check_sat_l N ZN.1 ξ (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (check_m (.bound 0) (.bound 1) (.bound 2)) (check_m_freeClosed _ _ _ rfl rfl rfl) ξ).mpr
    apply (check_sat_l M Z.1 (image_env_l e ξ) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Check_d M b (e (s i)) (t i)
    rw [se i]
    exact names i
  let β : Formula 1 4 := co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : β.FreeClosed := co_w2_m_freeClosed ψ _ _ _ _ rfl rfl rfl rfl
  have forceN := (co_force_elem_l e Z.1 ZN.1 (@elem) β cl (a' 16) (a' 17) (a' 18) t').mpr forces
  obtain ⟨j,jc,jf,ji⟩ := check_map_l ON ZN gen gb
  have w2 := co_w2_forces_l ZN ON gen gb j jc ψ t' namesN forceN
  have put := co_witness_outer_reflect_l CN d' wfN hwN hΩN zeroN P' (de.symm ▸ xDN) ψ
    pairN lettersN codesN (wfN.apply d'.η) rankN bVN rVN oβN powN sizeN τβN prodN powN' sizeN' ρβN
    ON gen j gb ji jf jc (fun hn hm proj ns u hu => w2 _ _ _ _ hn hm proj ns u hu)
  let u := co_rw_source_l (a' 0) (a' 4) (a' 5) (a' 6) P'.c P'.k.val P'.J.val P'.a.val (a' 13) (a' 14) (a' 15)
  have hΩN' : N.IsHartogsNumber J (a' 1) (a' 0) := hΩN
  have out := (kh_hmem_elem_l Z ZN e (@elem) (hΩN'.isCardinal ZN J) (a' 3) (co_witness_reflect_m ψ) u).mp put
  have eq : e ∘ u = co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C := by
    dsimp only [u]
    rw [show P'.c = a' 8 from ce,show P'.k.val = a' 10 from ke,show P'.J.val = a' 11 from je,show P'.a.val = a' 12 from ae]
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))))))))) i
  exact eq ▸ out

end YesMetaZFC.SetTheory.Pmax
