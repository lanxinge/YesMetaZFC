import YesMetaZFC.SetTheory.Pmax.Prep.LevyCollapse
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import YesMetaZFC.Model.Forcing.Closed.Extension
import YesMetaZFC.SetTheory.Ideal.CountableClubTrace
import YesMetaZFC.SetTheory.BinaryWitnessClub

/-! # 从平稳迹提取地面可数壳和 Lévy 主条件 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 实际可数相容族的并是坍缩条件，且低于族的每个成员。 -/
theorem co_lcoll_compatible_union_l {ω κ J B R A : M.Domain}
    (hw : M.IsOmega ω) (col : Lcoll_d I ω κ J B R)
    (small : M.CardinalLessOrEqual I A ω) (sub : M.MemberSubset A B)
    (comp : ∀ p q, M.mem p A → M.mem q A →
      ∃ t, Below_d M B R B t p ∧ Below_d M B R B t q) :
    ∃ u, M.IsUnionOf u A ∧ M.mem u B ∧ ∀ p, M.mem p A → Below_d M B R B u p := by
  obtain ⟨u,hu⟩ := KP.exists_union K A
  have fields {p} (pA : M.mem p A) := (col.1 p).mp (sub p pA)
  have count := ZFC.countable_union_l I CM hw small hu (fun p hp => (fields hp).2.2)
  have funu : M.IsSetFunction I u := by
    refine ⟨?_,?_⟩
    · intro a au
      obtain ⟨p,pA,ap⟩ := (hu a).mp au
      exact (fields pA).1.1 a ap
    · rintro x y z ⟨a,axy,au⟩ ⟨b,bxz,bu⟩
      obtain ⟨p,pA,ap⟩ := (hu a).mp au
      obtain ⟨q,qA,bq⟩ := (hu b).mp bu
      obtain ⟨t,tp,tq⟩ := comp p q pA qA
      have ha := ((col.2.2 t p).mp tp.2.2).2.2 a ap
      have bt := ((col.2.2 t q).mp tq.2.2).2.2 b bq
      exact ((col.1 t).mp tp.1).1.2 x y z ⟨a,axy,ha⟩ ⟨b,bxz,bt⟩
  have uB : M.mem u B := (col.1 u).mpr ⟨funu,fun x y ⟨a,axy,au⟩ => by
    obtain ⟨p,pA,ap⟩ := (hu a).mp au
    exact (fields pA).2.1 x y ⟨a,axy,ap⟩,count⟩
  refine ⟨u,hu,uB,fun p pA => ⟨uB,fun e => KP.mem_irrefl_d K B (e ▸ uB),?_⟩⟩
  exact (col.2.2 u p).mpr ⟨uB,sub p pA,fun x xp => (hu x).mpr ⟨p,pA,xp⟩⟩

/-- 在接受任意一个指定真实条件的同时，取到地面可数壳中原泛型全部条件的共同加强。 -/
theorem co_lcoll_master_extend_l {ω κ J B R A s : M.Domain}
    (hw : M.IsOmega ω) (col : Lcoll_d I ω κ J B R)
    {G : M.Domain → Prop} (g : Generic_d M B R B G)
    (small : M.CardinalLessOrEqual I A ω) (all : ∀ p, M.mem p A → G p) (sg : G s) :
    ∃ r, Below_d M B R B r s ∧ ∀ p, M.mem p A → Below_d M B R B r p := by
  obtain ⟨T,hT⟩ := KP.exists_insert K A s
  have tg p (hp : M.mem p T) : G p := ((hT p).mp hp).elim (all p) (fun eq => eq ▸ sg)
  obtain ⟨r,_,_,lower⟩ := co_lcoll_compatible_union_l CM hw col
    (ZF.countable_insert_l I Z hw small hT) (fun p h => (g.proper p (tg p h)).1) (by
      intro p q hp hq
      obtain ⟨t,ht,tp,tq⟩ := g.directed p q (tg p hp) (tg q hq)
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
  obtain ⟨_,wE,kE,_,_⟩ := lcoll_on_preserves_omega1_stationary_l CM O hw hκ
    (lcoll_on_closed_l CM hw col).1 g bg e ei ef ev
  obtain ⟨U,ug,_⟩ := g.value_set_l Z O e (fun a => (gval_check_map_l O Z g bg e ev a (e a)).mpr rfl)
  obtain ⟨v,hv⟩ := KP.exists_singleton (ZF.modelsKP ZE) (e q)
  obtain ⟨o,eo,_⟩ := wE.1.1
  have empty : E.CardinalLessOrEqual IE o (e ω) :=
    ZF.exists_inclusionInjection ZE IE (fun x hx => (eo x hx).elim)
  have smallv := ZF.countable_insert_l IE ZE wE empty
    (fun x => (hv x).trans ⟨Or.inr,fun h => h.elim (fun hx => (eo x hx).elim) id⟩)
  have vH : E.MemberSubset v (e H) := fun x h => ((hv x).mp h).symm ▸ em.mpr (BH q (g.proper q qg).1)
  obtain ⟨C₁,c₁,c₁read⟩ := cc_club_above_l IE ZE wE club vH smallv
  let ρ : Env E 1 := ⟨fun _ => U,fun _ => U⟩
  let φ : UnarySchema 3 := {body := .conj (.mem .newest (.bound 2)) (.mem .newest (.bound 3))}
  have read D a p : φ.denote ((ρ.push D).push a) p ↔ E.mem p D ∧ E.mem p U :=
    (Formula.satisfies_conj_iff ..).trans
      (and_congr (Formula.satisfies_mem_iff ..) (Formula.satisfies_mem_iff ..))
  obtain ⟨C₂,c₂,meet⟩ := ZFC.bw_club_l IE CE wE c₁ φ ρ
  have κH' : E.MemberSubset (e κ) (e H) := fun x h => by
    obtain ⟨a,ak,rfl⟩ := (ef κ x).mp h
    exact em.mpr (κH a ak)
  obtain ⟨F,C₀,fF,c₀,_,tr⟩ := cc_trace_club_l IE CE wE kE κH' c₂
  obtain ⟨a,as,ac⟩ := stat.2 C₀ c₀
  obtain ⟨α,ακ,rfl⟩ := (ef κ a).mp (stat.1 a as)
  obtain ⟨Y,yC,ay⟩ := fF.2.2 (e α) (em.mpr ακ)
  have hits := (meet Y yC).2
  obtain ⟨yC₀,vY⟩ := (c₁read Y).mp (meet Y yC).1
  have yq := vY (e q) ((hv (e q)).mpr rfl)
  obtain ⟨X,xH,small,eq⟩ := no_new_countable_l O Z g hw (lcoll_on_closed_l CM hw col).2.1 bg e ev ef
    (c₂.members Y yC).1 (c₂.members Y yC).2
  subst Y
  have trace β (hβ : M.mem β κ) : M.mem β X ↔ M.mem β α :=
    em.symm.trans ((tr (e α) (e X) ac ay (e β) (em.mpr hβ)).trans em)
  obtain ⟨Y,inter⟩ := KP.intersection_exists_d (ZF.modelsKP ZE) (e X) U
  have ysub : E.MemberSubset Y (e X) := fun x hx => ((inter x).mp hx).1
  have countY : E.CardinalLessOrEqual IE Y (e ω) := by
    obtain ⟨_,hf⟩ := ZF.exists_inclusionInjection ZE IE ysub
    obtain ⟨_,hi⟩ := small
    exact ZF.exists_compositionInjection ZE IE hf (image_injection_l e ei ef hi)
  obtain ⟨A,_,smallA,aeq⟩ := no_new_countable_l O Z g hw (lcoll_on_closed_l CM hw col).2.1 bg e ev ef ysub countY
  have exactA p : M.mem p A ↔ M.mem p X ∧ G p := by
    have ge : E.mem (e p) U ↔ G p := (ug (e p)).trans
      ⟨fun ⟨r,hr,rp⟩ => ei rp ▸ hr,fun h => ⟨p,h,rfl⟩⟩
    exact em.symm.trans ((aeq ▸ inter (e p) :
      E.mem (e p) (e A) ↔ E.mem (e p) (e X) ∧ E.mem (e p) U).trans (and_congr em ge))
  have qX := em.mp yq
  refine ⟨α,X,A,ακ,as,xH,small,yC₀,qX,trace,exactA,smallA,?_⟩
  intro s sg
  obtain ⟨r,rs,lower⟩ := co_lcoll_master_extend_l CM hw col g smallA
    (fun p h => ((exactA p).mp h).2) sg
  have rq := lower q ((exactA q).mpr ⟨qX,qg⟩)
  refine ⟨r,rs,rq,⟨rs.1,rs.2.1,?_⟩,lower⟩
  intro D dX dense t tr
  have univ : ∃ p, M.mem p D ∧ G p := by
    obtain ⟨p,pg,pD⟩ := g.meets q qg D (fun _ h => dense.2 _ h.1 h.2.1)
    exact ⟨p,pD,pg⟩
  have ex : ∃ x, E.mem x (e H) ∧ φ.denote ((ρ.push (e D)).push (e q)) x := by
    obtain ⟨p,pD,pg⟩ := univ
    exact ⟨e p,em.mpr (BH p (g.proper p pg).1),(read _ _ _).mpr ⟨em.mpr pD,(ug _).mpr ⟨p,pg,rfl⟩⟩⟩
  obtain ⟨x,xX,hx⟩ := hits (e D) (e q) (em.mpr dX) yq ex
  obtain ⟨p,pX,rfl⟩ := (ef X x).mp xX
  obtain ⟨pD,pU⟩ := (read _ _ _).mp hx
  obtain ⟨p',p'g,ep⟩ := (ug _).mp pU
  have pg : G p := ei ep ▸ p'g
  have rp := lower p ((exactA p).mpr ⟨pX,pg⟩)
  exact ⟨p,em.mp pD,pX,t,below_refl_l O tr.1 tr.2.1,
    (below_trans_l O (g.proper p pg).1 tr rp).2.2⟩

end YesMetaZFC.SetTheory.Pmax
