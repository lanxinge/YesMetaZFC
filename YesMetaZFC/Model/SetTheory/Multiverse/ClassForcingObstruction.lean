import YesMetaZFC.Model.SetTheory.Multiverse.CollapseName
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 类压缩可以破坏幂集公理

每个地集合 A 都有一个集合名称，读取类泛型在 ω × A 上的图。
若扩张有 P(ω)，取该幂集名称的地支撑。局部值图和泛型限制图合成
一个从 ω 出发的部分满射。对它作 Cantor 对角化即得矛盾。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u

/-- 这个类偏序的泛型扩张若满足有界分离，地面 ω 的像就没有幂集。 -/
theorem mv_collapse_bad_poset_l (B : Mv_bg_m.{u}) (M : B.world_m) (Z : M.native_l.Models ZF) :
    ∃ P : Mv_poset_m M B.omega, ∀ (G : B.model.Domain) (N : B.world_m),
      P.generic_d G → P.extension_d G N → Sep0_schema_d N.native_l →
      ∃ a : N.native_l.Domain, ¬ ∃ L, N.native_l.IsPowerSetOf L a := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega Z
  obtain_dep ⟨P,cond,ord⟩ := mv_collapse_poset_l B M Z hw
  refine ⟨P,fun G N g ext sep => ?_⟩
  obtain_dep ⟨j,v,h⟩ := ext
  obtain_dep ⟨empty,hit,agree⟩ := mv_collapse_generic_l (Z := Z) hw P cond ord g
  obtain_dep ⟨b,hb⟩ := KP.exists_empty K
  have bG := empty b hb
  have value (a : M.native_l.Domain) : ∃ y : N.native_l.Domain,
      B.model.PairMember B.pair_l a.val y.val j := by
    obtain_dep ⟨y,hy,p⟩ := h.ground.1.2.2 a.val a.property
    exact ⟨⟨y,hy⟩,p⟩
  obtain_dep ⟨e,ej⟩ := Classical.axiomOfChoice value
  have row (a : M.native_l.Domain) (y : N.native_l.Domain) :
      B.model.PairMember B.pair_l a.val y.val j ↔ e a = y :=
    ⟨fun p => Subtype.ext (h.ground.1.1.2 _ _ _ (ej a) p),fun eq => eq ▸ ej a⟩
  have ei : Function.Injective e := by
    intro a a' eq
    exact Subtype.ext (h.ground.2 _ _ _ ((row a (e a')).mpr eq) (ej a'))
  have full (a : M.native_l.Domain) (y : N.native_l.Domain) :
      N.native_l.mem y (e a) ↔ ∃ x, M.native_l.mem x a ∧ e x = y :=
    (h.members a (e a) y (ej a)).trans (exists_congr fun x => and_congr_right fun _ => row x y)
  have em {a x : M.native_l.Domain} : N.native_l.mem (e x) (e a) ↔ M.native_l.mem x a :=
    image_member_l e ei full
  -- 每个地集合的限制名称求出一个单值图，泛型命中性给出其满射性。
  have collapse (A : M.native_l.Domain) : ∃ r : N.native_l.Domain,
      (∀ i x y, Entry_d N.native_l i x r → Entry_d N.native_l i y r → x = y) ∧
      ∀ x, N.native_l.mem x (e A) → ∃ i, N.native_l.mem i (e w) ∧ Entry_d N.native_l i x r := by
    obtain_dep ⟨D,τ,bD,nt,dc,tr⟩ := mv_collapse_name_l Z hw hb A
    have nt' : P.name_d τ := by
      obtain_dep ⟨S,tS,supp⟩ := nt
      refine ⟨S,tS,fun t ht q hq => ?_⟩
      obtain_dep ⟨s,p,sp,sS,pD⟩ := supp t ht q hq
      exact ⟨s,p,sp,sS,(cond p).mpr (dc p pD)⟩
    obtain_dep ⟨r,vr⟩ := h.total τ nt'
    have read (y : N.native_l.Domain) : N.native_l.mem y r ↔
        ∃ i a t p : M.native_l.Domain, M.native_l.mem i w ∧ M.native_l.mem a A ∧ I.Codes t i a ∧
          M.native_l.IsSingletonOf p t ∧ B.model.mem p.val G ∧ y = e t := by
      refine (h.value τ r y nt' vr).trans ⟨?_,?_⟩
      · rintro ⟨s,p,sp,pG,sy⟩
        obtain_dep ⟨i,a,t,iw,aA,it,cs,pt⟩ := (tr s p).mp sp
        have se := h.check b t s (e t) bG cs (ej t)
        exact_pack ⟨i,a,t,p,iw,aA,it,pt,pG,h.unique s y (e t) sy se⟩
      · rintro ⟨i,a,t,p,iw,aA,it,pt,pG,rfl⟩
        obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M.native_l Z bD t
        exact ⟨s,p,(tr s p).mpr ⟨i,a,t,iw,aA,it,cs,pt⟩,pG,h.check b t s (e t) bG cs (ej t)⟩
    have pull {i y : N.native_l.Domain} (iy : Entry_d N.native_l i y r) :
        ∃ n a p : M.native_l.Domain, B.model.mem p.val G ∧
          M.native_l.PairMember I n a p ∧ e n = i ∧ e a = y := by
      obtain_dep ⟨s,sp,sr⟩ := iy
      obtain_dep ⟨n,a,t,p,_,_,it,pt,pG,rfl⟩ := (read s).mp sr
      obtain_dep ⟨ni,ay⟩ := kpair_injective_l N.native_l (image_kpair_l e full it) sp
      exact_pack ⟨n,a,p,pG,⟨t,it,(pt t).mpr rfl⟩,ni,ay⟩
    refine ⟨r,?_,?_⟩
    · intro i y z iy iz
      obtain_dep ⟨n,a,p,pG,np,ni,ay⟩ := pull iy
      obtain_dep ⟨m,c,q,qG,mq,mi,cz⟩ := pull iz
      have e₀ : m = n := ei (mi.trans ni.symm)
      have ac := agree n a c p q pG qG np (e₀ ▸ mq)
      exact ay.symm.trans ((congrArg e ac).trans cz)
    · intro x hx
      obtain ⟨a,aA,rfl⟩ := (full A x).mp hx
      obtain_dep ⟨i,t,p,iw,it,pt,pG⟩ := hit a
      exact ⟨e i,em.mpr iw, e t,image_kpair_l e full it,(read (e t)).mpr ⟨i,a,t,p,iw,aA,it,pt,pG,rfl⟩⟩
  refine ⟨e w,?_⟩
  rintro ⟨L,hL⟩
  obtain_dep ⟨τ,nt,τL⟩ := h.onto L
  have nt₀ := nt
  obtain_dep ⟨S,tS,hs⟩ := nt
  obtain_dep ⟨F,hF,_⟩ := h.local_graph S hs
  obtain_dep ⟨r,ru,ro⟩ := collapse S
  have Fr (a y : N.native_l.Domain) :
      Entry_d N.native_l a y F ↔ ∃ t : M.native_l.Domain, M.native_l.mem t S ∧ e t = a ∧
        B.model.PairMember B.pair_l t.val y.val v :=
    (hF a y).trans (exists_congr fun t => and_congr_right fun _ => and_congr_left fun _ => row t a)
  have Fu {a x y : N.native_l.Domain} (ax : Entry_d N.native_l a x F) (ay : Entry_d N.native_l a y F) : x = y := by
    obtain_dep ⟨t,_,ta,tx⟩ := (Fr a x).mp ax
    obtain_dep ⟨s,_,sa,sy⟩ := (Fr a y).mp ay
    exact h.unique t x y tx (ei (sa.trans ta.symm) ▸ sy)
  have onto (y : N.native_l.Domain) (yL : N.native_l.mem y L) :
      ∃ i, N.native_l.mem i (e w) ∧ ∃ a, N.native_l.mem a (e S) ∧
        Entry_d N.native_l i a r ∧ Entry_d N.native_l a y F := by
    obtain_dep ⟨t,p,tp,_,ty⟩ := (h.value τ L y nt₀ τL).mp yL
    obtain_dep ⟨k,kt,kτ⟩ := tp
    obtain_dep ⟨s,p',ks,sS,_⟩ := hs τ tS k kτ
    have tS' := (kpair_injective_l M.native_l kt ks).1.symm ▸ sS
    have teS := em.mpr tS'
    obtain_dep ⟨i,iw,ie⟩ := ro (e t) teS
    exact_pack ⟨i,iw,e t,teS,ie,(Fr (e t) y).mpr ⟨t,tS',rfl,ty⟩⟩
  -- 中间值限于地支撑 e(S)，输出限于候选幂集 L，因而对角分离是有界的。
  let ρ : Env N.native_l 4 := ⟨fun i => [r,F,e S,L].get i,fun _ => r⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ .neg (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5) (.conj
      (rd_entry0_m (.bound 2) (.bound 1) (.bound 3)) (.conj
        (rd_entry0_m (.bound 1) .newest (.bound 4)) (.mem (.bound 2) .newest)))))
    delta0 := deltaₛ .neg (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem _ _))))) }
  obtain_dep ⟨D,hD⟩ := sep φ ρ (e w)
  have diag i : N.native_l.mem i D ↔ N.native_l.mem i (e w) ∧ ¬ ∃ a, N.native_l.mem a (e S) ∧
      ∃ y, N.native_l.mem y L ∧ Entry_d N.native_l i a r ∧ Entry_d N.native_l a y F ∧ N.native_l.mem i y := by
    refine (hD i).trans (and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,Formula.satisfies_neg_iff,
      Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l h.ext,Formula.satisfies_mem_iff]
    rfl
  have DL := (hL D).mpr fun x hx => ((diag x).mp hx).1
  obtain_dep ⟨i,iw,a,aS,ia,aD⟩ := onto D DL
  by_cases hx : N.native_l.mem i D
  · exact ((diag i).mp hx).2 ⟨a,aS,D,DL,ia,aD,hx⟩
  · apply hx
    refine (diag i).mpr ⟨iw,fun ⟨s,_,y,_,is,sy,iy⟩ => ?_⟩
    exact hx (Fu ((ru i s a is ia) ▸ sy) aD ▸ iy)

end YesMetaZFC.SetTheory.Multiverse
