import YesMetaZFC.SetTheory.Pmax.Prep.LevyCollapse
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Closed.Extension
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.SetTheory.BinaryWitnessClub
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection
import YesMetaZFC.Model.Forcing.Proper.Generic.Evaluation

section _merged_0_PreparationMaster
/-! # 从平稳迹提取地面可数壳和 Lévy 主条件 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 实际可数相容族的并是坍缩条件，且低于族的每个成员。 -/
theorem co_lcoll_compatible_union_l {ω κ J B R A : M.Domain}
    (hw : M.IsOmega ω) (col : Lcoll_d I ω κ J B R)
    (small : M.CardinalLessOrEqual I A ω) (sub : M.MemberSubset A B)
    (comp : ∀ p q, M.mem p A → M.mem q A →
      ∃ t, Below_d M B R B t p ∧ Below_d M B R B t q) :
    ∃ u, M.IsUnionOf u A ∧ M.mem u B ∧ ∀ p, M.mem p A → Below_d M B R B u p := by
  obtain_dep ⟨u,hu⟩ := KP.exists_union K A
  have fields {p} (pA : M.mem p A) := (col.1 p).mp (sub p pA)
  have count := ZFC.countable_union_l I CM hw small hu (fun p hp => (fields hp).2.2)
  have funu : M.IsSetFunction I u := by
    refine ⟨?_,?_⟩
    · intro a au
      obtain_dep ⟨p,pA,ap⟩ := (hu a).mp au
      exact (fields pA).1.1 a ap
    · rintro x y z ⟨a,axy,au⟩ ⟨b,bxz,bu⟩
      obtain_dep ⟨p,pA,ap⟩ := (hu a).mp au
      obtain_dep ⟨q,qA,bq⟩ := (hu b).mp bu
      obtain_dep ⟨t,tp,tq⟩ := comp p q pA qA
      have ha := ((col.2.2 t p).mp tp.2.2).2.2 a ap
      have bt := ((col.2.2 t q).mp tq.2.2).2.2 b bq
      exact ((col.1 t).mp tp.1).1.2 x y z ⟨a,axy,ha⟩ ⟨b,bxz,bt⟩
  have uB : M.mem u B := (col.1 u).mpr ⟨funu,fun x y ⟨a,axy,au⟩ => by
    obtain_dep ⟨p,pA,ap⟩ := (hu a).mp au
    exact (fields pA).2.1 x y ⟨a,axy,ap⟩,count⟩
  refine ⟨u,hu,uB,fun p pA => ⟨uB,fun e => KP.mem_irrefl_d K B (e ▸ uB),?_⟩⟩
  exact (col.2.2 u p).mpr ⟨uB,sub p pA,fun x xp => (hu x).mpr ⟨p,pA,xp⟩⟩

/-- 在接受任意一个指定真实条件的同时，取到地面可数壳中原泛型全部条件的共同加强。 -/
theorem co_lcoll_master_extend_l {ω κ J B R A s : M.Domain}
    (hw : M.IsOmega ω) (col : Lcoll_d I ω κ J B R)
    {G : M.Domain → Prop} (g : Generic_d M B R B G)
    (small : M.CardinalLessOrEqual I A ω) (all : ∀ p, M.mem p A → G p) (sg : G s) :
    ∃ r, Below_d M B R B r s ∧ ∀ p, M.mem p A → Below_d M B R B r p := by
  obtain_dep ⟨T,hT⟩ := KP.exists_insert K A s
  have tg p (hp : M.mem p T) : G p := ((hT p).mp hp).elim (all p) (fun eq => eq ▸ sg)
  obtain_dep ⟨r,_,_,lower⟩ := co_lcoll_compatible_union_l CM hw col
    (ZF.countable_insert_l I Z hw small hT) (fun p h => (g.proper p (tg p h)).1) (by
      intro p q hp hq
      obtain_dep ⟨t,ht,tp,tq⟩ := g.directed p q (tg p hp) (tg q hq)
      have tB := g.proper t ht
      exact ⟨t,⟨tB.1,tB.2,tp⟩,⟨tB.1,tB.2,tq⟩⟩)
  exact ⟨r,lower s ((hT s).mpr (.inr rfl)),fun p hp => lower p ((hT p).mpr (.inl hp))⟩

/-- 平稳迹上的实际可数壳可降到地面。主条件可同时吸收原泛型中另行选定的条件。 -/
theorem co_lcoll_stationary_master_l {ω κ J B R b q H : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsHartogsNumber I κ ω) (col : Lcoll_d I ω κ J B R)
    (κH : M.MemberSubset κ H) (BH : M.MemberSubset B H)
    {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b) (qg : G q)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    {S C : (extension_l M Z B R B G).Domain} (stat : Oc_stationary_d (e κ) S)
    (club : Cc_club_d (kp_pair_l (ZF.modelsKP
      (preserves_zf_l (lcoll_on_order_l Z col).1 Z g))) (e ω) (e H) C) :
    ∃ α X A, M.mem α κ ∧ (extension_l M Z B R B G).mem (e α) S ∧
      M.MemberSubset X H ∧ M.CardinalLessOrEqual I X ω ∧ (extension_l M Z B R B G).mem (e X) C ∧
      M.mem q X ∧ (∀ β, M.mem β κ → (M.mem β X ↔ M.mem β α)) ∧
      (∀ p, M.mem p A ↔ M.mem p X ∧ G p) ∧ M.CardinalLessOrEqual I A ω ∧
      ∀ s, G s → ∃ r, Below_d M B R B r s ∧ Below_d M B R B r q ∧ Mstr_d M B R B X r ∧
        ∀ p, M.mem p A → Below_d M B R B r p := by
  let O := (lcoll_on_order_l Z col).1
  let E := extension_l M Z B R B G
  let CE := preserves_zfc_l O CM g
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have em {a d} : E.mem (e a) (e d) ↔ M.mem a d := image_member_l e ei ef
  obtain_dep ⟨_,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw col).1 g bg e ei ef ev
  obtain_dep ⟨U,ug,_⟩ := g.value_set_l Z O e (fun a => (gval_check_map_l O Z g bg e ev a (e a)).mpr rfl)
  obtain_dep ⟨v,hv⟩ := KP.exists_singleton (ZF.modelsKP ZE) (e q)
  obtain_dep ⟨o,eo,_⟩ := wE.1.1
  have empty : E.CardinalLessOrEqual IE o (e ω) :=
    ZF.exists_inclusionInjection ZE IE (fun x hx => (eo x hx).elim)
  have smallv := ZF.countable_insert_l IE ZE wE empty
    (fun x => (hv x).trans ⟨Or.inr,fun h => h.elim (fun hx => (eo x hx).elim) id⟩)
  have vH : E.MemberSubset v (e H) := fun x h => ((hv x).mp h).symm ▸ em.mpr (BH q (g.proper q qg).1)
  obtain_dep ⟨C₁,c₁,c₁read⟩ := cc_club_above_l IE ZE wE club vH smallv
  let ρ : Env E 1 := ⟨fun _ => U,fun _ => U⟩
  let φ : UnarySchema 3 := {code := .conj (.mem 0 2) (.mem 0 3)}
  have read D a p : φ.denote ((ρ.push D).push a) p ↔ E.mem p D ∧ E.mem p U := Iff.rfl
  obtain_dep ⟨C₂,c₂,meet⟩ := ZFC.bw_club_l IE CE wE c₁ φ ρ
  have κH' : E.MemberSubset (e κ) (e H) := fun x h => by
    obtain ⟨a,ak,rfl⟩ := (ef κ x).mp h
    exact em.mpr (κH a ak)
  obtain_dep ⟨F,C₀,fF,c₀,_,tr⟩ := cc_trace_club_l IE CE wE kE κH' c₂
  obtain_dep ⟨a,as,ac⟩ := stat.2 C₀ c₀
  obtain ⟨α,ακ,rfl⟩ := (ef κ a).mp (stat.1 a as)
  obtain_dep ⟨Y,yC,ay⟩ := fF.2.2 (e α) (em.mpr ακ)
  have hits := (meet Y yC).2
  obtain ⟨yC₀,vY⟩ := (c₁read Y).mp (meet Y yC).1
  have yq := vY (e q) ((hv (e q)).mpr rfl)
  obtain_dep ⟨X,xH,small,eq⟩ := no_new_countable_l O Z g hw (lcoll_on_closed_l CM hw col).2.1 bg e ev ef
    (c₂.members Y yC).1 (c₂.members Y yC).2
  subst Y
  have trace β (hβ : M.mem β κ) : M.mem β X ↔ M.mem β α :=
    em.symm.trans ((tr (e α) (e X) ac ay (e β) (em.mpr hβ)).trans em)
  obtain_dep ⟨Y,inter⟩ := KP.intersection_exists_d (ZF.modelsKP ZE) (e X) U
  have ysub : E.MemberSubset Y (e X) := fun x hx => ((inter x).mp hx).1
  have countY : E.CardinalLessOrEqual IE Y (e ω) := by
    obtain_dep ⟨_,hf⟩ := ZF.exists_inclusionInjection ZE IE ysub
    obtain_dep ⟨_,hi⟩ := small
    exact ZF.exists_compositionInjection ZE IE hf (image_injection_l e ei ef hi)
  obtain_dep ⟨A,_,smallA,aeq⟩ := no_new_countable_l O Z g hw (lcoll_on_closed_l CM hw col).2.1 bg e ev ef ysub countY
  have exactA p : M.mem p A ↔ M.mem p X ∧ G p := by
    have ge : E.mem (e p) U ↔ G p := (ug (e p)).trans
      ⟨fun ⟨r,hr,rp⟩ => ei rp ▸ hr,fun h => ⟨p,h,rfl⟩⟩
    exact em.symm.trans ((aeq ▸ inter (e p) :
      E.mem (e p) (e A) ↔ E.mem (e p) (e X) ∧ E.mem (e p) U).trans (and_congr em ge))
  have qX := em.mp yq
  refine_pack ⟨α,X,A,ακ,as,xH,small,yC₀,qX,trace,exactA,smallA,?_⟩
  intro s sg
  obtain_dep ⟨r,rs,lower⟩ := co_lcoll_master_extend_l CM hw col g smallA
    (fun p h => ((exactA p).mp h).2) sg
  have rq := lower q ((exactA q).mpr ⟨qX,qg⟩)
  refine ⟨r,rs,rq,⟨rs.1,rs.2.1,?_⟩,lower⟩
  intro D dX dense t tr
  have univ : ∃ p, M.mem p D ∧ G p := by
    obtain_dep ⟨p,pg,pD⟩ := g.meets q qg D (fun _ h => dense.2 _ h.1 h.2.1)
    exact ⟨p,pD,pg⟩
  have ex : ∃ x, E.mem x (e H) ∧ φ.denote ((ρ.push (e D)).push (e q)) x := by
    obtain_dep ⟨p,pD,pg⟩ := univ
    exact ⟨e p,em.mpr (BH p (g.proper p pg).1),(read _ _ _).mpr ⟨em.mpr pD,(ug _).mpr ⟨p,pg,rfl⟩⟩⟩
  obtain_dep ⟨x,xX,hx⟩ := hits (e D) (e q) (em.mpr dX) yq ex
  obtain ⟨p,pX,rfl⟩ := (ef X x).mp xX
  obtain_dep ⟨pD,pU⟩ := (read _ _ _).mp hx
  obtain_dep ⟨p',p'g,ep⟩ := (ug _).mp pU
  have pg : G p := ei ep ▸ p'g
  have rp := lower p ((exactA p).mpr ⟨pX,pg⟩)
  exact_pack ⟨p,em.mp pD,pX,t,below_refl_l O tr.1 tr.2.1,
    (below_trans_l O (g.proper p pg).1 tr rp).2.2⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationMaster

section _merged_1_PreparationMasterPool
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
  obtain_dep ⟨C₀,c₀,lookup⟩ := ZFC.bw_club_l I CM hw club φ ρ
  obtain_dep ⟨C₁,c₁,lift⟩ := ZFC.bw_club_l I CM hw c₀ ψ ρ
  refine ⟨C₁,c₁,fun X hX => ⟨(lookup X (lift X hX).1).1,fun x => ?_⟩⟩
  constructor
  · rintro ⟨s,sX,sx⟩
    obtain_dep ⟨ξ,hξ,ξx⟩ := bij.2 x (bound s x sx).2
    obtain_dep ⟨ξ',ξ'X,h⟩ := (lookup X (lift X hX).1).2 s s sX sX
      ⟨ξ,κK ξ hξ,(φread s ξ).mpr ⟨hξ,x,sx,ξx⟩⟩
    obtain_dep ⟨hξ',y,sy,ξ'y⟩ := (φread s ξ').mp h
    exact ⟨ξ',hξ',ξ'X,funF.2 s y x sy sx ▸ ξ'y⟩
  · rintro ⟨ξ,hξ,ξX,ξx⟩
    obtain_dep ⟨s,sx⟩ := onto x (bij.1.1.output_mem_of_pairMember ξx)
    obtain_dep ⟨s',s'X,h⟩ := (lift X hX).2 ξ ξ ξX ξX
      ⟨s,(bound s x sx).1,(ψread ξ s).mpr ⟨hξ,x,sx,ξx⟩⟩
    obtain_dep ⟨_,y,s'y,ξy⟩ := (ψread ξ s').mp h
    exact ⟨s',s'X,bij.1.1.1.2 ξ y x ξy ξx ▸ s'y⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
    obtain_dep ⟨tV,nt,_⟩ := (nμ.2 t p).mp ent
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
  obtain_dep ⟨S,spec⟩ := ng_source_exists_l M Z B V
  obtain_dep ⟨F,pair,edges⟩ := ng_graph_l O Z g (incl.1 b bB)
    (fun s hs => incl.2.2.2.2 s ((spec s).mp hs).2) e ev
  have read s x : Rd_entry_d s x F ↔ ∃ t, M.mem t V ∧ Name_d M B t ∧ e t = s ∧ Qval_d M P Q P G t x :=
    (edges s x).trans (exists_congr fun t => (and_congr (spec t) Iff.rfl).trans and_assoc)
  refine ⟨F,pair,read,fun x => (co_lcoll_pool_val_l CM O g bB bg nμ vμ x).trans ?_⟩
  constructor
  · rintro ⟨t,tV,nt,value⟩
    exact ⟨e t,(read (e t) x).mpr ⟨t,tV,nt,rfl,value⟩⟩
  · rintro ⟨s,ent⟩
    obtain_dep ⟨t,tV,nt,_,value⟩ := (read s x).mp ent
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
  obtain_dep ⟨_,wE,_,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw whole).1 g bg e ei ef ev
  obtain_dep ⟨F,pair,read,range⟩ := co_lcoll_pool_graph_l CM sub early whole bB g bg e ev nμ vμ
  have funF : E.IsSetFunction (kp_pair_l (ZF.modelsKP ZE)) F := ⟨pair,fun s x y ex ey => by
    obtain_dep ⟨t,_,_,et,tx⟩ := (read s x).mp ex
    obtain_dep ⟨u,_,_,eu,uy⟩ := (read s y).mp ey
    have eq := ei (eu.trans et.symm)
    exact qval_unique_l tx (eq ▸ uy)⟩
  obtain_dep ⟨C₁,c₁,exactPool⟩ := co_pool_trace_club_l CE wE club proj.1 funF
    (fun s x ent => by
      obtain_dep ⟨t,tV,_,rfl,_⟩ := (read s x).mp ent
      exact ⟨em.mpr (VK t tV),(range x).mpr ⟨e t,ent⟩⟩)
    (fun x hx => (range x).mp hx)
    (fun ξ hξ => by obtain ⟨a,ak,rfl⟩ := (ef κ ξ).mp hξ; exact em.mpr (κK a ak))
  obtain_dep ⟨α,X,A,ακ,αS,xK,cnt,Xc,qX,trace,readA,cntA,master⟩ :=
    co_lcoll_stationary_master_l CM hw hκ whole κK PK g bg qg e ei ef ev stat c₁
  obtain_dep ⟨_,Bad,bD,hit⟩ := (proj.2.2 (e α)).mp (inT (e α) αS)
  obtain ⟨X₀,read₀⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X V
  have cnt₀ : M.CardinalLessOrEqual I X₀ ω := by
    obtain_dep ⟨_,a⟩ := ZF.exists_inclusionInjection Z I (fun x hx => ((read₀ x).mp hx).1)
    obtain_dep ⟨_,b⟩ := cnt
    exact ZF.exists_compositionInjection Z I a b
  have trace' ξ (hξ : E.mem ξ (e κ)) : E.mem ξ (e X) ↔ E.mem ξ (e α) := by
    obtain ⟨a,ak,rfl⟩ := (ef κ ξ).mp hξ
    exact em.trans ((trace a ak).trans em.symm)
  refine_pack ⟨α,X,X₀,A,Bad,ακ,inY (e α) αS,bD,xK,cnt,(exactPool (e X) Xc).1,qX,trace,read₀,cnt₀,?_,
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
      obtain_dep ⟨t,tV,nt,rfl,tx⟩ := (read s x).mp edge
      exact ⟨t,(read₀ t).mpr ⟨em.mp sX,tV⟩,nt,tx⟩
    · rintro ⟨t,t₀,nt,tx⟩
      obtain_dep ⟨tX,tV⟩ := (read₀ t).mp t₀
      exact ⟨e t,em.mpr tX,(read (e t) x).mpr ⟨t,tV,nt,rfl,tx⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationMasterPool
