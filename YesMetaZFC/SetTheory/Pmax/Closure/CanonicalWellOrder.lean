import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedDenseLR
import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.SetTheory.OrdinalChoice

section _merged_0_CriticalPairedGeneric
/-! # 将同一俱乐部证书送入实际泛型极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v s
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{s}}

/-- 两个末像的规范函数比较。双射、俱乐部和实际序型位于同一个扩张。 -/
noncomputable def Cl_canonical_agreement_d (K : E.Models KP) (Ω U V : E.Domain) : Prop :=
  ∃ γ π D, E.IsOrdinal γ ∧ E.IsSetBijectionFromTo (kp_pair_l K) π Ω γ ∧
    Oc_club_d Ω D ∧ Cl_canonical_match_d D γ π U V

variable (W : N.Models ZF) (ZE : E.Models ZF)
local_alias "k" => ZF.modelsKP W
local_alias "K" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l K

/-- 证书的两张比较像经实际末腿，精确等于下方根的原参数像。 -/
theorem cl_paired_generic_read_l {ω Ω z q U V : N.Domain} {G : N.Domain → Prop}
    {T Q F H u Y a b j₀ A₀ : E.Domain} {j : N.Domain → E.Domain}
    (ji : Function.Injective j) (jf : ∀ x y, E.mem y (j x) ↔ ∃ b, N.mem b x ∧ j b = y)
    (hw : E.IsOmega (j ω)) (S : Co_pmax_condition_d W ω Ω z q)
    (root : Co_generic_root_d W ZE j G A₀ S T Q F H u Y) {f : N.Domain}
    (mark : Cl_paired_in_d S.D S.k.val f U V) (comp : It_comp_d (j f) u j₀) (fn : E.IsSetFunction I j₀)
    (ua : Rd_entry_d (j U) a j₀) (vb : Rd_entry_d (j V) b j₀) :
    Cl_canonical_agreement_d K (j Ω) a b := by
  obtain_dep ⟨γ,γS,π,πS,D,dS,C,cS,B,bS,L,lS,uc,vd,data⟩ := mark
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,sm,cone,_,zu,ku,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf k K S.src
  have map := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have send (x : N.Domain) (xS : N.mem x S.D) := map.1.1.2.2 (j x) ((image_member_l j ji jf).mpr xS)
  obtain_dep ⟨γ',_,rγ⟩ := send γ γS
  obtain_dep ⟨π',_,rπ⟩ := send π πS
  obtain_dep ⟨D',_,rd⟩ := send D dS
  obtain_dep ⟨C',_,rc⟩ := send C cS
  obtain_dep ⟨B',_,rb⟩ := send B bS
  obtain_dep ⟨L',_,rl⟩ := send L lS
  have entry := image_entry_iff_l j ji jf (KP.exists_pair k) ZE.1
  have aC : C' = a := fn.2 _ _ _ ((comp.2 _ _).mpr ⟨j C,(entry ..).mp uc,rc⟩) ua
  have bB : B' = b := fn.2 _ _ _ ((comp.2 _ _).mpr ⟨j B,(entry ..).mp vd,rb⟩) vb
  let ρ : Env N 7 := ⟨Fin.cases S.k.val (Fin.cases γ (Fin.cases π (Fin.cases D
    (Fin.cases C (Fin.cases B (fun _ => L)))))),fun _ => γ⟩
  let σ : Env E 7 := ⟨Fin.cases (j Ω) (Fin.cases γ' (Fin.cases π' (Fin.cases D'
    (Fin.cases C' (Fin.cases B' (fun _ => L')))))),fun _ => γ'⟩
  let φ : Formula 1 7 := cl_paired_data0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have old : Formula.satisfies ρ φ := (cl_paired_data0_sat_l k ρ ..).mpr data
  have lifted := (delta0_image_l j ji jf (cl_paired_data0_delta_l ..) ρ).mp old
  have move := smap_delta_l I ZE hw (image_transitive_l j jf S.transitive) tr src sm map φ
    (cl_paired_data0_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) (cl_paired_data0_delta_l ..)
    (image_env_l j ρ) σ (Fin.cases ku (Fin.cases rγ (Fin.cases rπ (Fin.cases rd (Fin.cases rc (Fin.cases rb fun _ => rl))))))
  have h : Cl_paired_data0_d (j Ω) γ' π' D' C' B' L' := (cl_paired_data0_sat_l K σ ..).mp (move.mp lifted)
  exact ⟨γ',π',D',aC ▸ bB ▸ h.read_l K⟩

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z)
local_alias "LR" => InnerModel.Relative.lr_model_l Z
local_alias "L" => InnerModel.Relative.lr_model_zf_l Z

/-- 原泛型命中比较稠密集。使用同一对原根及加强根的末腿读取 (E4)。 -/
theorem cl_paired_generic_lr_l {ω Ω Λ m B₀ K₀ A z : M.Domain}
    {w h z₀ B R p U V C : (LR).Domain} {G : (LR).Domain → Prop} {j : (LR).Domain → E.Domain}
    {A₀ a b T Q F H u Y : E.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (hΩ : M.IsHartogsNumber I₀ Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ b, M.mem b Λ ∧ M.mem a b ∧ Woodin_d I₀ b)
    (Λm : M.mem Λ m) (meas : Measurable_d I₀ m)
    (b₀ : Baire_d I₀ ω B₀) (k₀ : Tc_d B₀ K₀) (la : La_d K₀ A) (sub : M.MemberSubset A B₀)
    (zero : ∀ y, ¬ M.mem y z) (ew : w.val = ω) (eh : h.val = Ω) (ez : z₀.val = z)
    (inner : Co_pmax_poset_d L w h z₀ B R) (outer : Co_pmax_poset_d Z ω Ω z B.val R.val)
    (generic : Generic_d LR B R B G) (gp : G p)
    (ji : Function.Injective j) (jf : ∀ x y, E.mem y (j x) ↔ ∃ b, (LR).mem b x ∧ j b = y)
    (ow : E.IsOmega (j w))
    (roots : ∀ q, G q → ∀ S : Co_pmax_condition_d L w h z₀ q, ∃ T Q F H u Y,
      Co_generic_root_d L ZE j G A₀ S T Q F H u Y)
    (P : Co_pmax_condition_d L w h z₀ p) (root : Co_generic_root_d L ZE j G A₀ P T Q F H u Y)
    (uP : (LR).mem U P.D) (vP : (LR).mem V P.D) (cP : (LR).mem C P.D)
    (uκ : M.MemberSubset U.val P.k.val.val) (vp : Id_pos_d P.k.val.val P.J.val.val V.val)
    (cp : Id_pos_d P.k.val.val P.J.val.val C.val) (dis : Cl_pair_disjoint_d V.val C.val)
    (ua : Rd_entry_d (j U) a u) (vb : Rd_entry_d (j V) b u) : Cl_canonical_agreement_d K (j h) a b := by
  let e : (LR).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ hx => Subtype.ext hx
  have ef := lr_inclusion_full_l Z
  have mem {x y : (LR).Domain} := image_member_l e ei ef (a := x) (b := y)
  have wfL : WellFounded (LR).mem := Subrelation.wf (fun hh => mem.mpr hh) (InvImage.wf e wf)
  obtain_dep ⟨w₀,h₀,ew₀,eh₀,hwL,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have we : w₀ = w := Subtype.ext (ew₀.trans ew.symm)
  have he : h₀ = h := Subtype.ext (eh₀.trans eh.symm)
  subst w₀ h₀
  have zeroL y (hy : (LR).mem y z₀) : False := zero (e y) (ez ▸ mem.mpr hy)
  have ew' : e w = ω := ew
  have eh' : e h = Ω := eh
  have hw' : M.IsOmega (e w) := ew'.symm ▸ hw
  have hΩ' : M.IsHartogsNumber I₀ (e h) (e w) := ew'.symm ▸ eh'.symm ▸ hΩ
  have cover x (hx : Hmem_d I₀ (e h) x) : ∃ a, e a = x := ((hc x).mp (eh' ▸ hx)).imp fun _ h => h.1
  obtain_dep ⟨D,read,dense⟩ := cl_paired_dense_lr_l CM hw wf hΩ hΛ wΛ cof Λm meas b₀ k₀ la sub
    zero ew eh ez inner outer P uP vP cP uκ vp cp dis
  let ρ : Env LR 3 := ⟨fun i => [R,p,D].get i,fun _ => p⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (rd_entry0_m .newest (.bound 2) (.bound 1))
      (.conj (.neg (Formula.extensionalEq (.bound 2) .newest)) (.mem .newest (.bound 3))) }
  have pick q : φ.denote ρ q ↔ Entry_d LR q p R ∧ p ≠ q ∧ (LR).mem q D := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,rd_entry0_sat_l L.1,
      Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq L.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨q,gq,qp,ne,qd⟩ := generic_pick_l L generic ⟨3,φ,ρ,pick⟩ gp (fun r rp => by
    obtain_dep ⟨q,qr,ne,qd⟩ := dense r rp
    exact ⟨q,qr,inner.order.trans q r p qr.1 rp.1 (generic.proper p gp).1 qr.2.2 rp.2.2,ne,qd⟩)
  obtain_dep ⟨qb,t,arc,Y₀,tag,mark⟩ := (read q).mp qd
  obtain ⟨S⟩ := (inner.carrier q).mp qb
  have pq := ((inner.edges p q P S).mp qp).resolve_left ne
  obtain_dep ⟨_,row⟩ := P.row_l L wfL hwL
  obtain_dep ⟨_,tk,ta,tJ,_,_,_,_,_,_,_,_⟩ := cl_chain_archive_read_l L hwL P S row arc
  have same : Y₀ = S.D := congrFun (rt_tuple_inj_l (ta ▸ tJ ▸ tag) S.code) 0
  obtain_dep ⟨T',Q',F',H',u',Y',hq⟩ := roots q gq S
  obtain_dep ⟨_,_,comp,_,_⟩ := co_generic_root_compare_l L ZE CM e ei ef j ji jf wf hwL hw' ow hΩ'
    zeroL cover P S gq pq root hq arc
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,cone,_,zu,_,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf (ZF.modelsKP L) K P.src
  have fn := (cone.elementary _ _ _ _ _ zu root.history.first src.1).1.1.1
  exact cl_paired_generic_read_l L ZE ji jf ow S hq (same ▸ tk ▸ mark) comp fn ua vb

end
end YesMetaZFC.SetTheory.Pmax
end _merged_0_CriticalPairedGeneric

section _merged_1_CanonicalWellOrder
/-! # 从规范函数比较在纯 ZF 中良序化第一不可数幂集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一个目标序数的任意两张双射，在一个实际俱乐部上给出相同的初段序型。 -/
theorem cl_agreement_club_l {ω Ω γ p q : M.Domain} (hw : M.IsOmega ω) (wΩ : M.mem ω Ω)
    (reg : M.IsRegularCardinal I Ω)
    (bp : M.IsSetBijectionFromTo I p Ω γ) (bq : M.IsSetBijectionFromTo I q Ω γ) :
    ∃ C, Oc_club_d Ω C ∧ ∀ i, M.mem i C → ∀ a b, Cl_otp_d i γ p a → Cl_otp_d i γ q b → a = b := by
  obtain_dep ⟨ip,pinv,pr⟩ := ZF.exists_inverseBijectionWithPairs Z I bp
  obtain_dep ⟨iq,qinv,qr⟩ := ZF.exists_inverseBijectionWithPairs Z I bq
  have fp := fn0_of_function_l K bp.1.1
  have fq := fn0_of_function_l K bq.1.1
  have fi := fn0_of_function_l K pinv.1.1
  have fj := fn0_of_function_l K qinv.1.1
  obtain_dep ⟨f,hf⟩ := cp0_exists_l K fp fj
  obtain_dep ⟨g,hg⟩ := cp0_exists_l K fq fi
  obtain_dep ⟨C,hC,c⟩ := oc_fn_club_l I Z hw wΩ reg hf.1
  obtain_dep ⟨D,hD,d⟩ := oc_fn_club_l I Z hw wΩ reg hg.1
  obtain_dep ⟨E,hE,e⟩ := oc_inter_club_l I Z hw wΩ reg hC hD
  refine ⟨E,hE,?_⟩
  intro i hi a b ha hb
  obtain_dep ⟨ic,id⟩ := (e i).mp hi
  have same {x} : (∃ j, M.mem j i ∧ Rd_entry_d j x p) ↔ ∃ j, M.mem j i ∧ Rd_entry_d j x q := by
    constructor
    · rintro ⟨j,ji,jx⟩
      obtain_dep ⟨k,_,xk⟩ := fj.2.1 x (fp.bound_l jx).2
      exact ⟨k,((c i).mp ic).2.2 j k ji ((hf.value_l fp fj jx).mpr xk),(qr x k).mp xk⟩
    · rintro ⟨j,ji,jx⟩
      obtain_dep ⟨k,_,xk⟩ := fi.2.1 x (fq.bound_l jx).2
      exact ⟨k,((d i).mp id).2.2 j k ji ((hg.value_l fq fi jx).mpr xk),(pr x k).mp xk⟩
  obtain_dep ⟨S,R,F,s⟩ := ha
  obtain_dep ⟨T,L,G,t⟩ := hb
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
    obtain_dep ⟨A,a⟩ := ZF.separation_exists_d Z ψ η Ω
    exact ⟨A,fun x => (a x).trans (and_congr_right fun _ => readₛ cl_stationary_bit_sat_l Z.1 (η.push x) ..)⟩
  obtain_dep ⟨f,fn,data⟩ := ZF.ordinal_uniformize_l Z φ ρ hμ.1 (D := P) (fun X _ => by
    obtain_dep ⟨A,ax⟩ := code X
    obtain_dep ⟨γ,π,D,o,b,c,m⟩ := axiom₀ A (fun x hx => ((ax x).mp hx).1) bp cp apart
    exact ⟨γ,(read X γ).mpr ⟨A,π,D,ax,o,b,c,m⟩⟩) (fun X γ _ mark => by
    obtain_dep ⟨_,π,_,_,ord,bij,_⟩ := (read X γ).mp mark
    exact bound ord bij)
  refine ⟨μ,f,hμ,fn0_function_l K fn,?_⟩
  intro X Y γ xγ yγ
  obtain_dep ⟨A,p,D,ax,o,bp',d₀,xa⟩ := (read X γ).mp (data X γ xγ)
  obtain_dep ⟨A',q,E,ay,_,bq,d₁,ya⟩ := (read Y γ).mp (data Y γ yγ)
  obtain_dep ⟨T,tc,agree⟩ := cl_agreement_club_l Z hw wΩ reg bp' bq
  obtain_dep ⟨S,sc,ds⟩ := oc_inter_club_l I Z hw wΩ reg d₀ d₁
  obtain_dep ⟨L,lc,sl⟩ := oc_inter_club_l I Z hw wΩ reg sc tc
  have same i (hi : M.mem i L) : M.mem i A ↔ M.mem i A' := by
    obtain_dep ⟨iS,iT⟩ := (sl i).mp hi
    obtain_dep ⟨iD,iE⟩ := (ds i).mp iS
    obtain_dep ⟨a,ha,ab⟩ := xa i iD
    obtain_dep ⟨b,hb,bb⟩ := ya i iE
    exact ab.trans ((agree i iT a b ha hb) ▸ bb.symm)
  apply Z.1.eq_of_same_members
  intro i
  by_cases inside : M.mem i Ω
  · obtain_dep ⟨S,iS⟩ := family i inside
    have sp := pos i S iS
    have meet : ∃ a, M.mem a S ∧ M.mem a L := Classical.byContradiction fun h =>
      sp.2 ((ns S).mpr ⟨sp.1,L,lc,fun a ha hL => h ⟨a,ha,hL⟩⟩)
    obtain_dep ⟨a,aS,aL⟩ := meet
    have bit {X A} (r : ∀ x, M.mem x A ↔ M.mem x Ω ∧ Cl_stationary_bit_d F X x) : M.mem a A ↔ M.mem i X := by
      refine ⟨?_,fun iX => (r a).mpr ⟨sp.1 a aS,i,iX,S,iS,aS⟩⟩
      rintro aA
      obtain_dep ⟨_,j,jX,T,jT,aT⟩ := (r a).mp aA
      by_cases eq : i = j
      · exact eq ▸ jX
      · exact (dis i j S T iS jT eq a aS aT).elim
    exact (bit ax).symm.trans ((same a aL).trans (bit ay))
  · exact iff_of_false (fun hi => inside ((pow X).mp (fn.bound_l xγ).1 i hi))
      (fun hi => inside ((pow Y).mp (fn.bound_l yγ).1 i hi))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CanonicalWellOrder
