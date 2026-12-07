import YesMetaZFC.SetTheory.Stationary.CountableSharpFinish
import YesMetaZFC.SetTheory.Stationary.CountableRankTaskCodes

/-! # 原全乘积的实际地面真值与 SH33 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在完整地面任务域上由顶条件定义 Cρ；固定名称由规范检查构造产生。 -/
noncomputable def Cr_sharp_decision_d (ω δ B T σ J C : M.Domain) : Prop :=
  ∃ o s t, (∀ x, ¬ M.mem x o) ∧ Check_d M o ω s ∧ Check_d M o δ t ∧
    ∀ r, M.mem r C ↔ M.mem r J ∧ ∃ u, Check_d M o r u ∧
      Forces_d M B T B (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩ : Env M 4) o

noncomputable def Cr_top_d (ω δ P R σ r : M.Domain) : Prop :=
  ∃ o s t u, (∀ x, ¬ M.mem x o) ∧ Check_d M o ω s ∧ Check_d M o δ t ∧ Check_d M o r u ∧
    Forces_d M P R P (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩ : Env M 4) o

/-- 顶条件及其两个规范检查名固定后，只需选定查询码的检查名。 -/
theorem cr_top_checks_l (z : M.Models ZF) {ω δ P R σ r o s t : M.Domain}
    (empty : ∀ x, ¬ M.mem x o) (cs : Check_d M o ω s) (ct : Check_d M o δ t) :
    Cr_top_d ω δ P R σ r ↔ ∃ u, Check_d M o r u ∧
      Forces_d M P R P (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩ : Env M 4) o := by
  constructor
  · rintro ⟨o',s',t',u,empty',cs',ct',cu,force⟩
    have eq := z.1.eq_of_same_members o' o fun x => iff_of_false (empty' x) (empty x)
    subst o'
    have eqs := check_unique_l M z.1 (check_ind_l M z) o ω s' s cs' cs
    have eqt := check_unique_l M z.1 (check_ind_l M z) o δ t' t ct' ct
    exact ⟨u,cu,eqs ▸ eqt ▸ force⟩
  · rintro ⟨u,cu,force⟩
    exact_pack ⟨o,s,t,u,empty,cs,ct,cu,force⟩

theorem cr_decision_top_l (z : M.Models ZF) {ω δ P R σ J C r : M.Domain}
    (decision : Cr_sharp_decision_d ω δ P R σ J C) :
    M.mem r C ↔ M.mem r J ∧ Cr_top_d ω δ P R σ r := by
  obtain_dep ⟨o,s,t,empty,cs,ct,read⟩ := decision
  exact (read r).trans (and_congr_right fun _ => (cr_top_checks_l z empty cs ct).symm)

/-- 力迫公式由实际分离给出 Cρ，构造只使用原全乘积及地面任务域。 -/
theorem cr_sharp_decision_l {ω η δ B T σ J : M.Domain} (hw : M.IsOmega ω)
    (product : Fp_product_d Z ω η B T) : ∃ C, Cr_sharp_decision_d ω δ B T σ J C := by
  obtain_dep ⟨o,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have ho := (product.empty_top_l Z hw empty).1
  obtain_dep ⟨s,hs,_,_⟩ := zf_check_l M Z ho ω
  obtain_dep ⟨t,ht,_,_⟩ := zf_check_l M Z ho δ
  let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  let es : Fin 4 → Term 8 := fun i => [Term.bound 2,.bound 3,.bound 4,.newest].get i
  let ψ : UnarySchema 6 := {
    code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl,
      force_at_closed_l _ _ _ _ _ _ (cr_sharp_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))) rfl rfl rfl rfl⟩] .existsE (.conj (check_m (.bound 7) (.bound 1) .newest)
      (force_at_m φ es (.bound 5) (.bound 6) (.bound 5) (.bound 7))) }
  let ξ : Env M 6 := ⟨fun i => [s,σ,t,B,T,o].get i,fun _ => σ⟩
  obtain_dep ⟨C,spec⟩ := ZF.separation_exists_d Z ψ ξ J
  refine_pack ⟨C,o,s,t,empty,hs,ht,fun r => (spec r).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, ψ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    check_sat_l M Z.1,force_at_sat_l]
  apply exists_congr
  intro u
  refine and_congr_right fun _ => ?_
  have env : (⟨fun i => (es i).eval ((ξ.push r).push u),((ξ.push r).push u).free⟩ : Env M 4) =
      ⟨fun i => [s,σ,t,u].get i,fun _ => σ⟩ :=
    congrArg (fun a => (⟨a,fun _ => σ⟩ : Env M 4))
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [env]
  exact Iff.rfl

/-- 每个实际地面任务码的四个真值，按原 SH33 的顺序相接。 -/
noncomputable def Cr_sharp_chain_d {V : Structure} (e : M.Domain → E.Domain)
    (k : M.Domain → V.Domain) (J dg C : M.Domain) (BN : E.Domain) (D : V.Domain) : Prop :=
  ∀ r, M.mem r J →
    (M.mem r dg ↔ E.mem (e r) BN) ∧
    (E.mem (e r) BN ↔ V.mem (k r) D) ∧
    (V.mem (k r) D ↔ M.mem r C)

theorem cr_sharp33_l {V F : Structure}
    (e : M.Domain → E.Domain) (j : E.Domain → F.Domain) (l : V.Domain → F.Domain) (k : M.Domain → V.Domain)
    {W ω η δ B T σ J dg : M.Domain} {BN : E.Domain} {D : V.Domain}
    (hw : M.IsOmega ω) (product : Fp_product_d Z ω η B T)
    (sub : M.MemberSubset J W) (old : M.MemberSubset dg J)
    (origin : ∀ r, M.mem r J → (M.mem r dg ↔ E.mem (e r) BN))
    (maps : Cr_sharp_common_maps_d e j l k W) (same : l D = j BN)
    (trace : Cr_sharp_ground_d e W ω δ B T σ BN) :
    ∃ C, Cr_sharp_decision_d ω δ B T σ J C ∧ C = dg ∧ Cr_sharp_chain_d e k J dg C BN D := by
  obtain_dep ⟨C,hC⟩ := cr_sharp_decision_l hZFC hw (δ := δ) (σ := σ) (J := J) product
  obtain_dep ⟨o,s,t,empty,cs,ct,read⟩ := hC
  obtain_dep ⟨ji,jf,li,lf,fix⟩ := maps
  have base r (hr : M.mem r J) : E.mem (e r) BN ↔ M.mem r C := by
    constructor
    · intro h
      obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M Z (product.empty_top_l Z hw empty).1 r
      exact (read r).mpr ⟨hr,u,cu,(trace r (sub r hr) empty cs ct cu).mp h⟩
    · intro h
      obtain_dep ⟨_,u,cu,out⟩ := (read r).mp h
      exact (trace r (sub r hr) empty cs ct cu).mpr out
  have eq : C = dg := Z.1.eq_of_same_members C dg fun r =>
    ⟨fun h => (origin r ((read r).mp h).1).mpr ((base r ((read r).mp h).1).mpr h),
      fun h => (base r (old r h)).mp ((origin r (old r h)).mp h)⟩
  refine ⟨C,⟨o,s,t,empty,cs,ct,read⟩,eq,fun r hr => ⟨origin r hr,?_,?_⟩⟩
  · have out := (image_member_l j ji jf (a := e r) (b := BN)).symm
    rw [← same,← fix r (sub r hr)] at out
    exact out.trans (image_member_l l li lf)
  · have out := (image_member_l l li lf (a := k r) (b := D)).symm
    rw [same,fix r (sub r hr)] at out
    exact out.trans ((image_member_l j ji jf).trans (base r hr))

variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h

/-- 从原始低塔和同一共同泛型得到 SH32、SH33 与实际地面 Cρ。 -/
theorem cr_rank_sharp_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (meas : Measurable_d I m) (acc : Acc M.mem W) {β : M.Domain} (βm : M.mem β m)
    {A₀ q C R₀ C₀ S₀ j₀ D f P₀ F₀ : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A₀ q C R₀) (iso : Wc_iso_d C R₀ P₀ F₀)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) j₀ C₀ C)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (rel : Cr_rank_iso_d hZFC h e q j₀ f D b)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC)
    (tr : E.TransitiveSet P₀) (fixed : E.MemberSubset (e W) P₀)
    (pHeight : ∀ x, E.mem x P₀ ∧ E.IsOrdinal x ↔ E.mem x (e m))
    {np : Nonempty {x // E.mem x P₀}} (modelP : (rt_model_l P₀ np).Models ZFC)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H P₀ ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x)
    {B T σ : M.Domain} (product : Fp_product_d Z ω η B T) (name : Rp_name_d Z ω η B σ)
    (bW : M.mem B W) (tW : M.mem T W)
    {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop} (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ (A BN : E.Domain) (j : E.Domain → F.Domain) (H : F.Domain), F.MemberSubset H (j (e B)) ∧
      let G₀ := fun p => F.mem (j (e p)) H
      let U := extension_l M Z B T B G₀
      ∃ gH : Generic_d M B T B G₀,
        ∃ A_H, Qval_d M B T B G₀ σ A_H ∧
        ∃ (l : U.Domain → F.Domain) (k : M.Domain → U.Domain) (δ : M.Domain) (D_H : U.Domain) (X : F.Domain),
          F.TransitiveSet X ∧ F.mem H X ∧ F.mem (j BN) X ∧ l A_H = j A ∧ l D_H = j BN ∧
          (∃ nx : Nonempty {x // F.mem x X}, (rt_model_l X nx).Models ZFC) ∧
          M.mem δ m ∧ M.mem β δ ∧ Cr_sharp_common_maps_d e j l k W ∧
          (∀ a, Gval_d M B T B G₀ a (k a)) ∧
          U.IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gH))) (k δ) ∧
          (∃ μ, U.mem μ (k δ) ∧
            U.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gH))) A_H μ) ∧
          Cr_sharp_club_d (preserves_zf_l (product.order_l Z) Z gH) (k ω) A_H (k δ) D_H ∧
          Cr_long_d (preserves_zfc_l (product.order_l Z) hZFC gH) (k ω) A_H (fun a => F.mem (l a) (j BN)) ∧
          Cr_sharp_external_d (preserves_zfc_l (product.order_l Z) hZFC gH) e (k ω) A_H l (j BN) ∧
          ∃ (w J d : (N).Domain) (Jg dg Cρ : M.Domain),
            Cr_ground_blueprint_d hZFC h w J d Jg dg ∧ Cr_rank_copy_d hZFC h e q j₀ f d BN ∧
            Cr_sharp_decision_d ω δ B T σ Jg Cρ ∧ Cρ = dg ∧ Cr_sharp_chain_d e k Jg dg Cρ BN D_H := by
  obtain_dep ⟨A,BN,_,_,_,_,_,w,r,t,s,Y,c,H₀,J,d,g₀,R₁,it,tc,lev,_,_,_,rank,tb,within,_,src,space,wc,_,
    localY,en,incr,_,_,_,_,_,_,dc,_,rc,readA,ind,tasks,bp,ready,measured,_,Jg,dg,ground⟩ :=
    cr_rank_blueprint_l hZFC h z e ei ef meas quot iso lo map ib rel nd modelD
  obtain_dep ⟨_,above,reg,strong,_⟩ := measurable_fully_jonsson_l hZFC h.omega meas
  obtain_dep ⟨_,_,nb,model⟩ := cr_rank_model_l hZFC h ground.1 it ib above reg strong
  obtain_dep ⟨hwY,hrY,ny,zy,nspace,code,sY,sys,all⟩ := localY
  obtain_dep ⟨U,measure,large⟩ := measured
  obtain_dep ⟨j,H,sub,gH,A_H,av,l,k,δ,D_H,X,trX,hX,bX,abase,same,modelT,δm,βδ,maps,kg,regH,sizeH,sharp,long,ext,read⟩ :=
    cr_sharp_finish_l hZFC h z e ei ef hits inc meas acc βm quot iso lo map ib it rank within lev tc src space
      measure large ready en incr tasks bp ind zy nspace code sY sys all nb model rel wc rc dc nd modelD readA
      tr fixed pHeight modelP trace product name bW tW poset gen
  have origin := cr_rank_ground_trace_l hZFC h z e ei ef reg.isLimitOrdinal above acc quot ib tb lo.transitive rel wc dc ground
  obtain_dep ⟨Cρ,decision,equal,chain⟩ := cr_sharp33_l hZFC e j l k h.omega product
    (v_transitive_l I h.rank Jg ground.2.2.2.1) ground.2.2.2.2.1 origin maps same read
  exact_pack ⟨A,BN,j,H,sub,gH,A_H,av,l,k,δ,D_H,X,trX,hX,bX,abase,same,modelT,δm,βδ,maps,kg,regH,sizeH,sharp,long,ext,
    w,J,d,Jg,dg,Cρ,ground,dc,decision,equal,chain⟩

end YesMetaZFC.SetTheory.Stationary
