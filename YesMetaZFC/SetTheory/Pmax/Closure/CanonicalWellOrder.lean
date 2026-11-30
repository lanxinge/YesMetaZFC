import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedGeneric
import YesMetaZFC.SetTheory.OrdinalChoice

/-! # 从规范函数比较在纯 ZF 中良序化第一不可数幂集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 同一个目标序数的任意两张双射，在一个实际俱乐部上给出相同的初段序型。 -/
theorem cl_agreement_club_l {ω Ω γ p q : M.Domain} (hw : M.IsOmega ω) (wΩ : M.mem ω Ω)
    (reg : M.IsRegularCardinal I Ω)
    (bp : M.IsSetBijectionFromTo I p Ω γ) (bq : M.IsSetBijectionFromTo I q Ω γ) :
    ∃ C, Oc_club_d Ω C ∧ ∀ i, M.mem i C → ∀ a b, Cl_otp_d i γ p a → Cl_otp_d i γ q b → a = b := by
  obtain ⟨ip,pinv,pr⟩ := ZF.exists_inverseBijectionWithPairs Z I bp
  obtain ⟨iq,qinv,qr⟩ := ZF.exists_inverseBijectionWithPairs Z I bq
  have fp := fn0_of_function_l K bp.1.1
  have fq := fn0_of_function_l K bq.1.1
  have fi := fn0_of_function_l K pinv.1.1
  have fj := fn0_of_function_l K qinv.1.1
  obtain ⟨f,hf⟩ := cp0_exists_l K fp fj
  obtain ⟨g,hg⟩ := cp0_exists_l K fq fi
  obtain ⟨C,hC,c⟩ := oc_fn_club_l I Z hw wΩ reg hf.1
  obtain ⟨D,hD,d⟩ := oc_fn_club_l I Z hw wΩ reg hg.1
  obtain ⟨E,hE,e⟩ := oc_inter_club_l I Z hw wΩ reg hC hD
  refine ⟨E,hE,?_⟩
  intro i hi a b ha hb
  obtain ⟨ic,id⟩ := (e i).mp hi
  have same {x} : (∃ j, M.mem j i ∧ Rd_entry_d j x p) ↔ ∃ j, M.mem j i ∧ Rd_entry_d j x q := by
    constructor
    · rintro ⟨j,ji,jx⟩
      obtain ⟨k,_,xk⟩ := fj.2.1 x (fp.bound_l jx).2
      exact ⟨k,((c i).mp ic).2.2 j k ji ((hf.value_l fp fj jx).mpr xk),(qr x k).mp xk⟩
    · rintro ⟨j,ji,jx⟩
      obtain ⟨k,_,xk⟩ := fi.2.1 x (fq.bound_l jx).2
      exact ⟨k,((d i).mp id).2.2 j k ji ((hg.value_l fq fi jx).mpr xk),(pr x k).mp xk⟩
  obtain ⟨S,R,F,s⟩ := ha
  obtain ⟨T,L,G,t⟩ := hb
  have s' : Cl_slice0_d i γ q S R a F :=
    ⟨s.1,fun x xγ => (s.2.1 x xγ).trans same,s.2.2⟩
  exact cl_slice_unique_l K (ZF.separation_exists_d Z) s' t

private set_predicate Cl_stationary_bit_d / cl_stationary_bit_m (F X x) in M :=
  ⟪∃ ξ ∈ X, ∃ S, rd_entry0_sat_l(ξ,S,F) ∧ x ∈ S⟫

variable (K₀ : M.Models KP) in
private set_predicate Cl_canonical_gamma_d / cl_canonical_gamma_m (Ω F B X γ) in M using K₀, K₀.1, (kp_pair_l K₀) :=
  ⟪∃ A π C, (∀ x, x ∈ A ↔ x ∈ Ω ∧ Cl_stationary_bit_d(F,X,x)) ∧ KP.ord0_sat_l(γ) ∧
    Formula.satisfies_isBijectionFromTo_iff(π,Ω,γ) ∧ Oc_club_d(Ω,C) ∧ Cl_canonical_match_d(C,γ,π,A,B)⟫

/-- 对每个 Ω 子集取最小目标序数。任意两个编码在一个平稳块上可区分，故最小目标给单射。 -/
theorem cl_canonical_powerset_l {ω Ω NS F P B C : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (reg : M.IsRegularCardinal I Ω) (ns : Ns_ideal_d Ω NS)
    (pow : M.IsPowerSetOf P Ω) (bp : Id_pos_d Ω NS B) (cp : Id_pos_d Ω NS C) (apart : Cl_pair_disjoint_d B C)
    (family : ∀ i, M.mem i Ω → ∃ S, Rd_entry_d i S F)
    (pos : ∀ i S, Rd_entry_d i S F → Id_pos_d Ω NS S)
    (dis : ∀ i j S T, Rd_entry_d i S F → Rd_entry_d j T F → i ≠ j → Cl_pair_disjoint_d S T)
    (axiom₀ : ∀ A, M.MemberSubset A Ω → Id_pos_d Ω NS B → Id_pos_d Ω NS C → Cl_pair_disjoint_d B C →
      Cl_canonical_agreement_d K Ω A B) :
    ∃ μ f, M.IsHartogsNumber I μ Ω ∧ M.IsSetInjectionFromTo I f P μ := by
  obtain ⟨μ,hμ⟩ := ZF.exists_hartogsNumber Z I Ω
  let ρ : Env M 3 := ⟨fun i => [Ω,F,B].get i,fun _ => Ω⟩
  let φ : BinarySchema 3 := {code := closedₛ cl_canonical_gamma_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have read X γ : φ.denote ρ X γ ↔ Cl_canonical_gamma_d K Ω F B X γ := readₛ cl_canonical_gamma_sat_l K ((ρ.push X).push γ) ..
  have bound {γ π} (ord : M.IsOrdinal γ) (bij : M.IsSetBijectionFromTo I π Ω γ) : M.mem γ μ :=
    (hμ.2 γ ord).mpr ((ZF.exists_inverseBijection Z I bij).imp fun _ h => h.1)
  have code X : ∃ A, ∀ x, M.mem x A ↔ M.mem x Ω ∧ Cl_stationary_bit_d F X x := by
    let η : Env M 2 := ⟨Fin.cases F (fun _ => X),fun _ => F⟩
    let ψ : UnarySchema 2 := {code := closedₛ cl_stationary_bit_m (.bound 1) (.bound 2) .newest}
    obtain ⟨A,a⟩ := ZF.separation_exists_d Z ψ η Ω
    exact ⟨A,fun x => (a x).trans (and_congr_right fun _ => readₛ cl_stationary_bit_sat_l Z.1 (η.push x) ..)⟩
  obtain ⟨f,fn,data⟩ := ZF.ordinal_uniformize_l Z φ ρ hμ.1 (D := P) (fun X _ => by
    obtain ⟨A,ax⟩ := code X
    obtain ⟨γ,π,D,o,b,c,m⟩ := axiom₀ A (fun x hx => ((ax x).mp hx).1) bp cp apart
    exact ⟨γ,(read X γ).mpr ⟨A,π,D,ax,o,b,c,m⟩⟩) (fun X γ _ mark => by
    obtain ⟨_,π,_,_,ord,bij,_⟩ := (read X γ).mp mark
    exact bound ord bij)
  refine ⟨μ,f,hμ,fn0_function_l K fn,?_⟩
  intro X Y γ xγ yγ
  obtain ⟨A,p,D,ax,o,bp',d₀,xa⟩ := (read X γ).mp (data X γ xγ)
  obtain ⟨A',q,E,ay,_,bq,d₁,ya⟩ := (read Y γ).mp (data Y γ yγ)
  obtain ⟨T,tc,agree⟩ := cl_agreement_club_l Z hw wΩ reg bp' bq
  obtain ⟨S,sc,ds⟩ := oc_inter_club_l I Z hw wΩ reg d₀ d₁
  obtain ⟨L,lc,sl⟩ := oc_inter_club_l I Z hw wΩ reg sc tc
  have same i (hi : M.mem i L) : M.mem i A ↔ M.mem i A' := by
    obtain ⟨iS,iT⟩ := (sl i).mp hi
    obtain ⟨iD,iE⟩ := (ds i).mp iS
    obtain ⟨a,ha,ab⟩ := xa i iD
    obtain ⟨b,hb,bb⟩ := ya i iE
    exact ab.trans ((agree i iT a b ha hb) ▸ bb.symm)
  apply Z.1.eq_of_same_members
  intro i
  by_cases inside : M.mem i Ω
  · obtain ⟨S,iS⟩ := family i inside
    have sp := pos i S iS
    have meet : ∃ a, M.mem a S ∧ M.mem a L := Classical.byContradiction fun h =>
      sp.2 ((ns S).mpr ⟨sp.1,L,lc,fun a ha hL => h ⟨a,ha,hL⟩⟩)
    obtain ⟨a,aS,aL⟩ := meet
    have bit {X A} (r : ∀ x, M.mem x A ↔ M.mem x Ω ∧ Cl_stationary_bit_d F X x) : M.mem a A ↔ M.mem i X := by
      refine ⟨?_,fun iX => (r a).mpr ⟨sp.1 a aS,i,iX,S,iS,aS⟩⟩
      rintro aA
      obtain ⟨_,j,jX,T,jT,aT⟩ := (r a).mp aA
      by_cases eq : i = j
      · exact eq ▸ jX
      · exact (dis i j S T iS jT eq a aS aT).elim
    exact (bit ax).symm.trans ((same a aL).trans (bit ay))
  · exact iff_of_false (fun hi => inside ((pow X).mp (fn.bound_l xγ).1 i hi))
      (fun hi => inside ((pow Y).mp (fn.bound_l yγ).1 i hi))

end YesMetaZFC.SetTheory.Pmax
