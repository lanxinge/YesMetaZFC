import YesMetaZFC.SetTheory.Pmax.Closure.CriticalPairedDenseLR
import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare

/-! # 将同一俱乐部证书送入实际泛型极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v s
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{s}}

/-- 两个末像的规范函数比较。双射、俱乐部和实际序型位于同一个扩张。 -/
def Cl_canonical_agreement_d (K : E.Models KP) (Ω U V : E.Domain) : Prop :=
  ∃ γ π D, E.IsOrdinal γ ∧ E.IsSetBijectionFromTo (kp_pair_l K) π Ω γ ∧
    Oc_club_d Ω D ∧ Cl_canonical_match_d D γ π U V

variable (W : N.Models ZF) (ZE : E.Models ZF)
local notation "k" => ZF.modelsKP W
local notation "K" => ZF.modelsKP ZE
local notation "I" => kp_pair_l K

/-- 证书的两张比较像经实际末腿，精确等于下方根的原参数像。 -/
theorem cl_paired_generic_read_l {ω Ω z q U V : N.Domain} {G : N.Domain → Prop}
    {T Q F H u Y a b j₀ A₀ : E.Domain} {j : N.Domain → E.Domain}
    (ji : Function.Injective j) (jf : ∀ x y, E.mem y (j x) ↔ ∃ b, N.mem b x ∧ j b = y)
    (hw : E.IsOmega (j ω)) (S : Co_pmax_condition_d W ω Ω z q)
    (root : Co_generic_root_d W ZE j G A₀ S T Q F H u Y) {f : N.Domain}
    (mark : Cl_paired_in_d S.D S.k.val f U V) (comp : It_comp_d (j f) u j₀) (fn : E.IsSetFunction I j₀)
    (ua : Rd_entry_d (j U) a j₀) (vb : Rd_entry_d (j V) b j₀) :
    Cl_canonical_agreement_d K (j Ω) a b := by
  obtain ⟨γ,γS,π,πS,D,dS,C,cS,B,bS,L,lS,uc,vd,data⟩ := mark
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tr,sm,cone,_,zu,ku,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf k K S.src
  have map := cone.elementary _ _ _ _ _ zu root.history.first src.1
  have send (x : N.Domain) (xS : N.mem x S.D) := map.1.1.2.2 (j x) ((image_member_l j ji jf).mpr xS)
  obtain ⟨γ',_,rγ⟩ := send γ γS
  obtain ⟨π',_,rπ⟩ := send π πS
  obtain ⟨D',_,rd⟩ := send D dS
  obtain ⟨C',_,rc⟩ := send C cS
  obtain ⟨B',_,rb⟩ := send B bS
  obtain ⟨L',_,rl⟩ := send L lS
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
local notation "Z" => ZFC.models_zf_l CM
local notation "I₀" => kp_pair_l (ZF.modelsKP Z)
local notation "LR" => InnerModel.Relative.lr_model_l Z
local notation "L" => InnerModel.Relative.lr_model_zf_l Z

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
  obtain ⟨w₀,h₀,ew₀,eh₀,hwL,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have we : w₀ = w := Subtype.ext (ew₀.trans ew.symm)
  have he : h₀ = h := Subtype.ext (eh₀.trans eh.symm)
  subst w₀ h₀
  have zeroL y (hy : (LR).mem y z₀) : False := zero (e y) (ez ▸ mem.mpr hy)
  have ew' : e w = ω := ew
  have eh' : e h = Ω := eh
  have hw' : M.IsOmega (e w) := ew'.symm ▸ hw
  have hΩ' : M.IsHartogsNumber I₀ (e h) (e w) := ew'.symm ▸ eh'.symm ▸ hΩ
  have cover x (hx : Hmem_d I₀ (e h) x) : ∃ a, e a = x := ((hc x).mp (eh' ▸ hx)).imp fun _ h => h.1
  obtain ⟨D,read,dense⟩ := cl_paired_dense_lr_l CM hw wf hΩ hΛ wΛ cof Λm meas b₀ k₀ la sub
    zero ew eh ez inner outer P uP vP cP uκ vp cp dis
  let ρ : Env LR 3 := ⟨fun i => [R,p,D].get i,fun _ => p⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (rd_entry0_m .newest (.bound 2) (.bound 1))
      (.conj (.neg (Formula.extensionalEq (.bound 2) .newest)) (.mem .newest (.bound 3))) }
  have pick q : φ.denote ρ q ↔ Entry_d LR q p R ∧ p ≠ q ∧ (LR).mem q D := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,rd_entry0_sat_l L.1,
      Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq L.1,Formula.satisfies_mem_iff]
    rfl
  obtain ⟨q,gq,qp,ne,qd⟩ := generic_pick_l L generic ⟨3,φ,ρ,pick⟩ gp (fun r rp => by
    obtain ⟨q,qr,ne,qd⟩ := dense r rp
    exact ⟨q,qr,inner.order.trans q r p qr.1 rp.1 (generic.proper p gp).1 qr.2.2 rp.2.2,ne,qd⟩)
  obtain ⟨qb,t,arc,Y₀,tag,mark⟩ := (read q).mp qd
  obtain ⟨S⟩ := (inner.carrier q).mp qb
  have pq := ((inner.edges p q P S).mp qp).resolve_left ne
  obtain ⟨_,row⟩ := P.row_l L wfL hwL
  obtain ⟨_,tk,ta,tJ,_,_,_,_,_,_,_,_⟩ := cl_chain_archive_read_l L hwL P S row arc
  have same : Y₀ = S.D := congrFun (rt_tuple_inj_l (ta ▸ tJ ▸ tag) S.code) 0
  obtain ⟨T',Q',F',H',u',Y',hq⟩ := roots q gq S
  obtain ⟨_,_,comp,_,_⟩ := co_generic_root_compare_l L ZE CM e ei ef j ji jf wf hwL hw' ow hΩ'
    zeroL cover P S gq pq root hq arc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cone,_,zu,_,_,_,_⟩ := root.terminal
  have src := image_smem_l j ji jf (ZF.modelsKP L) K P.src
  have fn := (cone.elementary _ _ _ _ _ zu root.history.first src.1).1.1.1
  exact cl_paired_generic_read_l L ZE ji jf ow S hq (same ▸ tk ▸ mark) comp fn ua vb

end
end YesMetaZFC.SetTheory.Pmax
