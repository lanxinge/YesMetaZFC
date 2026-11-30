import YesMetaZFC.SetTheory.Pmax.Condition.PreparationMaster
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection
import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation

/-! # 主条件所选壳的原名字池取值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Co_pool_index_d / co_pool_index_m (κ F f s ξ) in M using (Extensional M) :=
  ⟪ξ ∈ κ ∧ ∃ x, rd_entry0_sat_l(s,x,F) ∧ rd_entry0_sat_l(ξ,x,f)⟫

/-- 同时对原名字的求值及反向选名闭合。由同一编号图读出的迹等于池在该壳上的值域。 -/
theorem co_pool_trace_club_l (CM : M.Models ZFC) {ω κ K H F f C : M.Domain}
    (hw : M.IsOmega ω)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω K C)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) f κ H)
    (funF : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) F)
    (bound : ∀ s x, Rd_entry_d s x F → M.mem s K ∧ M.mem x H)
    (onto : ∀ x, M.mem x H → ∃ s, Rd_entry_d s x F)
    (κK : M.MemberSubset κ K) :
    ∃ C', Cc_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω K C' ∧
      ∀ X, M.mem X C' → M.mem X C ∧ ∀ x,
        (∃ s, M.mem s X ∧ Rd_entry_d s x F) ↔
        ∃ ξ, M.mem ξ κ ∧ M.mem ξ X ∧ Rd_entry_d ξ x f := by
  let Z := ZFC.models_zf_l CM
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases F (fun _ => f)),fun _ => F⟩
  let φ : UnarySchema 5 := {code := closedₛ co_pool_index_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest}
  let ψ : UnarySchema 5 := {code := closedₛ co_pool_index_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 2)}
  have φread s ξ : φ.denote ((ρ.push s).push s) ξ ↔ Co_pool_index_d κ F f s ξ :=
    readₛ co_pool_index_sat_l Z.1 (((ρ.push s).push s).push ξ) (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest
  have ψread ξ s : ψ.denote ((ρ.push ξ).push ξ) s ↔ Co_pool_index_d κ F f s ξ :=
    readₛ co_pool_index_sat_l Z.1 (((ρ.push ξ).push ξ).push s) (.bound 3) (.bound 4) (.bound 5) .newest (.bound 2)
  obtain ⟨C₀,c₀,lookup⟩ := ZFC.bw_club_l I CM hw club φ ρ
  obtain ⟨C₁,c₁,lift⟩ := ZFC.bw_club_l I CM hw c₀ ψ ρ
  refine ⟨C₁,c₁,fun X hX => ⟨(lookup X (lift X hX).1).1,fun x => ?_⟩⟩
  constructor
  · rintro ⟨s,sX,sx⟩
    obtain ⟨ξ,hξ,ξx⟩ := bij.2 x (bound s x sx).2
    obtain ⟨ξ',ξ'X,h⟩ := (lookup X (lift X hX).1).2 s s sX sX
      ⟨ξ,κK ξ hξ,(φread s ξ).mpr ⟨hξ,x,sx,ξx⟩⟩
    obtain ⟨hξ',y,sy,ξ'y⟩ := (φread s ξ').mp h
    exact ⟨ξ',hξ',ξ'X,funF.2 s y x sy sx ▸ ξ'y⟩
  · rintro ⟨ξ,hξ,ξX,ξx⟩
    obtain ⟨s,sx⟩ := onto x (bij.1.1.output_mem_of_pairMember ξx)
    obtain ⟨s',s'X,h⟩ := (lift X hX).2 ξ ξ ξX ξX
      ⟨s,(bound s x sx).1,(ψread ξ s).mpr ⟨hξ,x,sx,ξx⟩⟩
    obtain ⟨_,y,s'y,ξy⟩ := (ψread ξ s').mp h
    exact ⟨s',s'X,bij.1.1.1.2 ξ y x ξy ξx ▸ s'y⟩

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 公共顶条件被接受时，较长坍缩上的值恰由首段名称给出。 -/
theorem co_lcoll_pool_val_l {B P Q V b μ : M.Domain}
    (O : Cond_order_d M P Q P) {G : M.Domain → Prop} (g : Generic_d M P Q P G)
    (bB : M.mem b B) (bg : G b) (nμ : Ng_name_d M B V μ)
    {H : (extension_l M Z P Q P G).Domain} (vμ : Qval_d M P Q P G μ H)
    (x : (extension_l M Z P Q P G).Domain) :
    (extension_l M Z P Q P G).mem x H ↔
      ∃ t, M.mem t V ∧ Name_d M B t ∧ Qval_d M P Q P G t x := by
  refine (qval_mem_l O Z g vμ).trans ?_
  constructor
  · rintro ⟨t,p,ent,_,value⟩
    obtain ⟨tV,nt,_⟩ := (nμ.2 t p).mp ent
    exact ⟨t,tV,nt,value⟩
  · rintro ⟨t,tV,nt,value⟩
    exact ⟨t,b,(nμ.2 t b).mpr ⟨tV,nt,bB⟩,bg,value⟩

/-- 扩张内的实际求值图仅使用固定首段名称，值域仍是原载体名的值。 -/
theorem co_lcoll_pool_graph_l {ω κ δ γ B R P Q V b μ : M.Domain}
    (sub : M.MemberSubset δ γ) (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ γ P Q)
    (bB : M.mem b B) {G : M.Domain → Prop} (g : Generic_d M P Q P G) (bg : G b)
    (e : M.Domain → (extension_l M Z P Q P G).Domain)
    (ev : ∀ a t, Check_d M b a t → Qval_d M P Q P G t (e a))
    (nμ : Ng_name_d M B V μ) {H : (extension_l M Z P Q P G).Domain} (vμ : Qval_d M P Q P G μ H) :
    let E := extension_l M Z P Q P G
    ∃ F : E.Domain, (∀ p, E.mem p F → ∃ s x, KPair_d E p s x) ∧
      (∀ s x, Rd_entry_d s x F ↔ ∃ t, M.mem t V ∧ Name_d M B t ∧ e t = s ∧ Qval_d M P Q P G t x) ∧
      ∀ x, E.mem x H ↔ ∃ s, Rd_entry_d s x F := by
  let E := extension_l M Z P Q P G
  let O := (lcoll_on_order_l Z whole).1
  have incl := lcoll_on_sub_l (ZF.modelsKP Z) sub early whole
  obtain ⟨S,spec⟩ := ng_source_exists_l M Z B V
  obtain ⟨F,pair,edges⟩ := ng_graph_l O Z g (incl.1 b bB)
    (fun s hs => incl.2.2.2.2 s ((spec s).mp hs).2) e ev
  have read s x : Rd_entry_d s x F ↔ ∃ t, M.mem t V ∧ Name_d M B t ∧ e t = s ∧ Qval_d M P Q P G t x :=
    (edges s x).trans (exists_congr fun t => (and_congr (spec t) Iff.rfl).trans and_assoc)
  refine ⟨F,pair,read,fun x => (co_lcoll_pool_val_l CM O g bB bg nμ vμ x).trans ?_⟩
  constructor
  · rintro ⟨t,tV,nt,value⟩
    exact ⟨e t,(read (e t) x).mpr ⟨t,tV,nt,rfl,value⟩⟩
  · rintro ⟨s,ent⟩
    obtain ⟨t,tV,nt,_,value⟩ := (read s x).mp ent
    exact ⟨t,tV,nt,value⟩

/-- 从实际平稳交得到地面壳、坏壳的完整原名字池及可吸收其他见证的主条件。 -/
theorem co_lcoll_master_bad_pool_l {ω κ δ γ B R P Q V b μ q K : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω)
    (sub : M.MemberSubset δ γ) (early : Lcoll_d I ω κ δ B R) (whole : Lcoll_d I ω κ γ P Q)
    (bB : M.mem b B) (κK : M.MemberSubset κ K) (PK : M.MemberSubset P K) (VK : M.MemberSubset V K)
    {G : M.Domain → Prop} (g : Generic_d M P Q P G) (bg : G b) (qg : G q)
    (e : M.Domain → (extension_l M Z P Q P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P Q P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a t, Check_d M b a t → Qval_d M P Q P G t (e a))
    (nμ : Ng_name_d M B V μ)
    {H D f T Y S C : (extension_l M Z P Q P G).Domain} (vμ : Qval_d M P Q P G μ H)
    (proj : Co_bad_projection_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g)))
      (e κ) H D f T)
    (stat : Oc_stationary_d (e κ) S)
    (inT : (extension_l M Z P Q P G).MemberSubset S T) (inY : (extension_l M Z P Q P G).MemberSubset S Y)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (lcoll_on_order_l Z whole).1 Z g)))
      (e ω) (e K) C) :
    let E := extension_l M Z P Q P G
    ∃ (α X X₀ A : M.Domain) (Bad : E.Domain), M.mem α κ ∧ E.mem (e α) Y ∧ E.mem Bad D ∧
      M.MemberSubset X K ∧ M.CardinalLessOrEqual I X ω ∧ E.mem (e X) C ∧
      M.mem q X ∧ (∀ β, M.mem β κ → (M.mem β X ↔ M.mem β α)) ∧
      (∀ x, M.mem x X₀ ↔ M.mem x X ∧ M.mem x V) ∧ M.CardinalLessOrEqual I X₀ ω ∧
      (∀ x, E.mem x Bad ↔ ∃ t, M.mem t X₀ ∧ Name_d M B t ∧ Qval_d M P Q P G t x) ∧
      (∀ p, M.mem p A ↔ M.mem p X ∧ G p) ∧ M.CardinalLessOrEqual I A ω ∧
      ∀ s, G s → ∃ r, Below_d M P Q P r s ∧ Below_d M P Q P r q ∧ Mstr_d M P Q P X r ∧
        ∀ p, M.mem p A → Below_d M P Q P r p := by
  let E := extension_l M Z P Q P G
  let O := (lcoll_on_order_l Z whole).1
  let CE := preserves_zfc_l O CM g
  let ZE := ZFC.models_zf_l CE
  have em {a y} : E.mem (e a) (e y) ↔ M.mem a y := image_member_l e ei ef
  obtain ⟨_,wE,_,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw whole).1 g bg e ei ef ev
  obtain ⟨F,pair,read,range⟩ := co_lcoll_pool_graph_l CM sub early whole bB g bg e ev nμ vμ
  have funF : E.IsSetFunction (kp_pair_l (ZF.modelsKP ZE)) F := ⟨pair,fun s x y ex ey => by
    obtain ⟨t,_,_,et,tx⟩ := (read s x).mp ex
    obtain ⟨u,_,_,eu,uy⟩ := (read s y).mp ey
    have eq := ei (eu.trans et.symm)
    exact qval_unique_l tx (eq ▸ uy)⟩
  obtain ⟨C₁,c₁,exactPool⟩ := co_pool_trace_club_l CE wE club proj.1 funF
    (fun s x ent => by
      obtain ⟨t,tV,_,rfl,_⟩ := (read s x).mp ent
      exact ⟨em.mpr (VK t tV),(range x).mpr ⟨e t,ent⟩⟩)
    (fun x hx => (range x).mp hx)
    (fun ξ hξ => by obtain ⟨a,ak,rfl⟩ := (ef κ ξ).mp hξ; exact em.mpr (κK a ak))
  obtain ⟨α,X,A,ακ,αS,xK,cnt,Xc,qX,trace,readA,cntA,master⟩ :=
    co_lcoll_stationary_master_l CM hw hκ whole κK PK g bg qg e ei ef ev stat c₁
  obtain ⟨_,Bad,bD,hit⟩ := (proj.2.2 (e α)).mp (inT (e α) αS)
  obtain ⟨X₀,read₀⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X V
  have cnt₀ : M.CardinalLessOrEqual I X₀ ω := by
    obtain ⟨_,a⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((read₀ x).mp hx).1)
    obtain ⟨_,b⟩ := cnt
    exact ZF.exists_compositionInjection Z I a b
  have trace' ξ (hξ : E.mem ξ (e κ)) : E.mem ξ (e X) ↔ E.mem ξ (e α) := by
    obtain ⟨a,ak,rfl⟩ := (ef κ ξ).mp hξ
    exact em.trans ((trace a ak).trans em.symm)
  refine ⟨α,X,X₀,A,Bad,ακ,inY (e α) αS,bD,xK,cnt,(exactPool (e X) Xc).1,qX,trace,read₀,cnt₀,?_,
    readA,cntA,master⟩
  intro x
  refine (hit x).trans (Iff.trans ?_ (((exactPool (e X) Xc).2 x).symm.trans ?_))
  · constructor
    · rintro ⟨ξ,ξα,ξx⟩
      have ξκ := (proj.1.1.1.input_mem_of_pairMember ξx)
      exact ⟨ξ,ξκ,(trace' ξ ξκ).mpr ξα,ξx⟩
    · rintro ⟨ξ,ξκ,ξX,ξx⟩
      exact ⟨ξ,(trace' ξ ξκ).mp ξX,ξx⟩
  · constructor
    · rintro ⟨s,sX,edge⟩
      obtain ⟨t,tV,nt,rfl,tx⟩ := (read s x).mp edge
      exact ⟨t,(read₀ t).mpr ⟨em.mp sX,tV⟩,nt,tx⟩
    · rintro ⟨t,t₀,nt,tx⟩
      obtain ⟨tX,tV⟩ := (read₀ t).mp t₀
      exact ⟨e t,em.mpr tX,(read (e t) x).mpr ⟨t,tV,nt,rfl,tx⟩⟩

end YesMetaZFC.SetTheory.Pmax
