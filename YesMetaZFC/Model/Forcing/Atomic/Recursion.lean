import YesMetaZFC.Model.Forcing.Check.Syntax
import YesMetaZFC.Model.Forcing.Names.Realization
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 内部原子力迫的带条件双模拟公式

三元组 (p,s,t) 表示条件 p 下名称 s 与 t 的等同。匹配要求在每个非零加强下，
还能加强到某个带权子名称匹配；两侧同时要求这一条件。所有关系证书都是模型集合。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Triple_d / triple_m (q p s t) in M :=
  ⟪∃ a, kpair_sat_l(a, s, t) ∧ kpair_sat_l(q, p, a)⟫

set_predicate Rel_d / rel_m (F p s t) in M :=
  ⟪∃ q, triple_sat_l(q, p, s, t) ∧ q ∈ F⟫

set_predicate Below_d / below_m (B R z q p) in M :=
  ⟪q ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q, z) ∧ entry_sat_l(q, p, R)⟫

variable (hE : Extensional M) (k : Bool) in
set_predicate Match_wit_d / match_wit_m (B R z F q a t) in M using k, hE :=
  ⟪∃ r d c, below_sat_l(B, R, z, r, q) ∧ entry_sat_l(d, c, t) ∧ entry_sat_l(r, c, R) ∧
    (if k then rel_sat_l(F, r, d, a) else rel_sat_l(F, r, a, d))⟫

variable (hE : Extensional M) (k : Bool) in
set_predicate Match_d / match_m (B R z F p s t) in M using k, hE :=
  ⟪∀ a b, entry_sat_l(a, b, s) → (∀ q, below_sat_l(B, R, z, q, p) → entry_sat_l(q, b, R) →
    match_wit_sat_l(B, R, z, F, q, a, t))⟫

set_predicate Bisim_d / bisim_m (B R z F) in M :=
  ⟪∀ p s t, rel_sat_l(F, p, s, t) → match_sat_l[false] (B, R, z, F, p, s, t) ∧
    match_sat_l[true] (B, R, z, F, p, t, s)⟫

/-- 对条件集中的 p，内部集合双模拟是等号力迫的证书。 -/
set_predicate Eq_force_d / eq_force_m (B R z p s t) in M :=
  ⟪p ∈ B ∧ (∃ F, bisim_sat_l(B, R, z, F) ∧ rel_sat_l(F, p, s, t))⟫




theorem triple_inj_l {q p s t p' s' t'} (h : Triple_d M q p s t) (k : Triple_d M q p' s' t') :
    p = p' ∧ s = s' ∧ t = t' := by
  obtain_dep ⟨a, ha, hq⟩ := h
  obtain_dep ⟨a', ha', hq'⟩ := k
  obtain ⟨hp, rfl⟩ := kpair_injective_l M hq hq'
  exact ⟨hp, kpair_injective_l M ha ha'⟩

theorem rel_mono_l {F G} (h : ∀ q, M.mem q F → M.mem q G) {p s t}
    (hF : Rel_d M F p s t) : Rel_d M G p s t :=
  hF.elim fun q hq => ⟨q, hq.1, h q hq.2⟩

theorem match_mono_l {F G} (h : ∀ q, M.mem q F → M.mem q G) (k : Bool) {B R z p s t}
    (hf : Match_d M k B R z F p s t) : Match_d M k B R z G p s t := by
  intro a b hab q hq hqb
  obtain_dep ⟨r, d, c, hr, hd, hc, hf⟩ := hf a b hab q hq hqb
  refine_pack ⟨r, d, c, hr, hd, hc, ?_⟩
  cases k <;> exact rel_mono_l M h hf

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部最大带条件双模拟

在内部三元组集合的幂集中分离双模拟，再取并。最大关系满足原子等号的匹配方程；
证明只用实际分离公式与集合运算，不预设递归解、真值引理或外部完备性。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

noncomputable def Triple_carrier_d (B S X : M.Domain) : Prop := ∀ q, M.mem q X ↔
  ∃ p s t, M.mem p B ∧ M.mem s S ∧ M.mem t S ∧ Triple_d M q p s t

theorem triple_exists_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b)
    (p s t : M.Domain) : ∃ q, Triple_d M q p s t := by
  obtain_dep ⟨a, ha⟩ := (kpair_interpretation_l M hE hP).total s t
  obtain_dep ⟨q, hq⟩ := (kpair_interpretation_l M hE hP).total p a
  exact ⟨q, a, ha, hq⟩

theorem triple_carrier_l (kp : M.Models KP) (B S : M.Domain) :
    ∃ X, Triple_carrier_d M B S X := by
  obtain_dep ⟨T, hT⟩ := KP.kprod_exists_l kp S S
  obtain_dep ⟨X, hX⟩ := KP.kprod_exists_l kp B T
  refine ⟨X, fun q => (hX q).trans ?_⟩
  constructor
  · rintro ⟨p, hp, a, ha, hq⟩
    obtain_dep ⟨s, hs, t, ht, ha⟩ := (hT a).mp ha
    exact_pack ⟨p, s, t, hp, hs, ht, a, ha, hq⟩
  · rintro ⟨p, s, t, hp, hs, ht, a, ha, hq⟩
    exact ⟨p, hp, a, (hT a).mpr ⟨s, hs, t, ht, ha⟩, hq⟩

structure Max_bisim_d (B R z X F : M.Domain) : Prop where
  subset : ∀ q, M.mem q F → M.mem q X
  bisim : Bisim_d M B R z F
  greatest : ∀ G, (∀ q, M.mem q G → M.mem q X) → Bisim_d M B R z G →
    ∀ q, M.mem q G → M.mem q F

/-- 内部幂集分离出的所有双模拟的并，仍然是双模拟。 -/
theorem bisim_max_on_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (B R z : M.Domain) {X P : M.Domain} (hP : M.IsPowerSetOf P X) :
    ∃ F, Max_bisim_d M B R z X F := by
  let ρ : Env M 3 := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z
  let φ : UnarySchema 3 := { code := closedₛ bisim_m (.bound 3) (.bound 2) (.bound 1) (.bound 0) }
  obtain_dep ⟨C, hC⟩ := sep φ ρ P
  have hc G : M.mem G C ↔ (∀ q, M.mem q G → M.mem q X) ∧ Bisim_d M B R z G := by
    rw [hC G, hP G]
    exact and_congr_right fun _ => bisim_sat_l M kp.1 (ρ.push G) (.bound 3) (.bound 2) (.bound 1) (.bound 0)
  obtain_dep ⟨F, hF⟩ := KP.exists_union kp C
  have hg {G} (hG : M.mem G C) : ∀ q, M.mem q G → M.mem q F :=
    fun q hq => (hF q).mpr ⟨G, hG, hq⟩
  refine ⟨F, ⟨?_, ?_, fun G hG hb => hg ((hc G).mpr ⟨hG, hb⟩)⟩⟩
  · intro q hq
    obtain_dep ⟨G, hG, hq⟩ := (hF q).mp hq
    exact ((hc G).mp hG).1 q hq
  · rintro p s t ⟨q, hq, hqF⟩
    obtain_dep ⟨G, hG, hqG⟩ := (hF q).mp hqF
    obtain_dep ⟨hl, hr⟩ := ((hc G).mp hG).2 p s t ⟨q, hq, hqG⟩
    exact ⟨match_mono_l M (hg hG) false hl, match_mono_l M (hg hG) true hr⟩

theorem bisim_max_l (hZF : M.Models ZF) (B R z X : M.Domain) :
    ∃ F, Max_bisim_d M B R z X F := by
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet hZF X
  exact bisim_max_on_l M (ZF.modelsKP hZF) (ZF.separates_l hZF) B R z hP

section Bounded
open SetTheory.InnerModel

set_predicate Fb_rel_d / fb_rel_m (F p s t) in M using (Extensional M) :=
  ⟪∃ w ∈ F, ∃ v ∈ w, ∃ a ∈ v, kpair0_sat_l(w,p,a) ∧ kpair0_sat_l(a,s,t)⟫

theorem fb_rel_delta_l {n} (F p s t : Term n) : (fb_rel_m F p s t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

theorem fb_rel_iff_l {F p s t : M.Domain} : Fb_rel_d M F p s t ↔ Rel_d M F p s t := by
  constructor
  · rintro ⟨w,wF,v,hv,a,ha,c,d⟩
    exact ⟨w,⟨a,d,c⟩,wF⟩
  · rintro ⟨w,⟨a,d,c⟩,wF⟩
    obtain_dep ⟨v,vw,av⟩ := (kpair_union_l M c a).mpr (.inr rfl)
    exact_pack ⟨w,wF,v,vw,a,av,c,d⟩

variable (e : Extensional M) (k : Bool) in
private set_predicate Fb_match_d / fb_match_m (B R z S F p s t) in M using e, k :=
  ⟪∀ a ∈ S, ∀ b ∈ B, rd_entry0_sat_l(a,b,s) → ∀ q ∈ B,
    ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) → rd_entry0_sat_l(q,p,R) → rd_entry0_sat_l(q,b,R) →
    ∃ r ∈ B, ∃ d ∈ S, ∃ c ∈ B,
      ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ rd_entry0_sat_l(r,q,R) ∧
      rd_entry0_sat_l(d,c,t) ∧ rd_entry0_sat_l(r,c,R) ∧
      (if k then Fb_rel_d(F,r,d,a) else Fb_rel_d(F,r,a,d))⟫

private theorem fb_match_delta_l (k : Bool) {n} (B R z S F p s t : Term n) :
    (fb_match_m k B R z S F p s t).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (.neg (.atom ..))
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) ?_))))))
  refine .existsMem _ (.existsMem _ (.existsMem _ (.conj (.neg (.atom ..)) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) ?_))))))
  cases k <;> exact fb_rel_delta_l ..

private theorem fb_match_iff_l (k : Bool) {B R z S F p s t : M.Domain}
    (hS : Supp_d M B S) (hs : M.mem s S) (ht : M.mem t S) :
    Fb_match_d M k B R z S F p s t ↔ Match_d M k B R z F p s t := by
  have rel {r a d : M.Domain} :
      (if k then Fb_rel_d M F r d a else Fb_rel_d M F r a d) ↔
      (if k then Rel_d M F r d a else Rel_d M F r a d) := by
    cases k <;> exact fb_rel_iff_l M
  constructor
  · intro h a b ab q hq qb
    obtain_dep ⟨aS,bB⟩ := supp_entry_l M hS hs ab
    obtain_dep ⟨r,rB,d,dS,c,cB,rz,rq,dc,rc,rd⟩ := h a aS b bB ab q hq.1 hq.2.1 hq.2.2 qb
    exact_pack ⟨r,d,c,⟨rB,rz,rq⟩,dc,rc,rel.mp rd⟩
  · intro h a _ b _ ab q qB qz qp qb
    obtain_dep ⟨r,d,c,hr,dc,rc,rd⟩ := h a b ab q ⟨qB,qz,qp⟩ qb
    obtain_dep ⟨dS,cB⟩ := supp_entry_l M hS ht dc
    exact_pack ⟨r,hr.1,d,dS,c,cB,hr.2.1,hr.2.2,dc,rc,rel.mpr rd⟩

variable (e : Extensional M) in
private set_predicate Fb_cert_d / fb_cert_m (B R z S X F) in M using e :=
  ⟪F ⊆ X ∧ ∀ p ∈ B, ∀ s ∈ S, ∀ t ∈ S, Fb_rel_d(F,p,s,t) →
    fb_match_sat_l[false](B,R,z,S,F,p,s,t) ∧ fb_match_sat_l[true](B,R,z,S,F,p,t,s)⟫

private theorem fb_cert_delta_l {n} (B R z S X F : Term n) : (fb_cert_m B R z S X F).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.forallMem _ (.forallMem _ (.imp (fb_rel_delta_l ..)
    (.conj (fb_match_delta_l false ..) (fb_match_delta_l true ..))))))

private theorem fb_cert_iff_l {B R z S X F : M.Domain} (hS : Supp_d M B S)
    (hX : Triple_carrier_d M B S X) :
    Fb_cert_d M B R z S X F ↔ M.MemberSubset F X ∧ Bisim_d M B R z F := by
  constructor
  · intro h
    refine ⟨h.1,fun p s t rel => ?_⟩
    obtain_dep ⟨q,tag,qF⟩ := rel
    obtain_dep ⟨p',s',t',pB,sS,tS,tag'⟩ := (hX q).mp (h.1 q qF)
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj_l M tag tag'
    obtain_dep ⟨left,right⟩ := h.2 p pB s sS t tS ((fb_rel_iff_l M).mpr ⟨q,tag,qF⟩)
    exact ⟨(fb_match_iff_l M false hS sS tS).mp left,(fb_match_iff_l M true hS tS sS).mp right⟩
  · rintro ⟨sub,sim⟩
    refine ⟨sub,fun p _ s sS t tS rel => ?_⟩
    obtain_dep ⟨left,right⟩ := sim p s t ((fb_rel_iff_l M).mp rel)
    exact ⟨(fb_match_iff_l M false hS sS tS).mpr left,(fb_match_iff_l M true hS tS sS).mpr right⟩

/-- 支撑已闭时，每个可模拟三元组只需收集一个有界证书。收集证书的并得到最大关系。 -/
theorem bisim_max_support_l (kp : M.Models KP) (sep : Sep_schema_d M) {B R z S X : M.Domain}
    (hS : Supp_d M B S) (hX : Triple_carrier_d M B S X) :
    ∃ F, Max_bisim_d M B R z X F := by
  let ρ : Env M 5 := ⟨fun i => [B,R,z,S,X].get i,fun _ => B⟩
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ .conj (.mem (.bound 1) .newest) (fb_cert_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest)
    delta0 := deltaₛ .conj (.mem ..) (fb_cert_delta_l ..) }
  have sat q F : φ.toBinarySchema.denote ρ q F ↔ M.mem q F ∧ Fb_cert_d M B R z S X F := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,fb_cert_sat_l M kp.1]
    rfl
  let ψ : UnarySchema 5 := {code := .existsE φ.code}
  have live q : ψ.denote ρ q ↔ ∃ F, M.mem q F ∧ Fb_cert_d M B R z S X F :=
    exists_congr fun F => sat q F
  obtain_dep ⟨D,cut⟩ := sep ψ ρ X
  obtain_dep ⟨W,cover⟩ := KP.collection_exists_d kp φ ρ D (fun q qD =>
    ((live q).mp ((cut q).mp qD).2).imp fun F h => (sat q F).mpr h)
  let χ : Delta0UnarySchema 5 := {
    code := closedₛ fb_cert_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ fb_cert_delta_l .. }
  obtain_dep ⟨C,box⟩ := KP.separation_exists_d kp χ ρ W
  have valid F : M.mem F C ↔ M.mem F W ∧ Fb_cert_d M B R z S X F :=
    by
      rw [box F]
      simp only [schema_eval, χ, fb_cert_sat_l M kp.1]
      rfl
  obtain_dep ⟨F,u⟩ := KP.exists_union kp C
  have join {G} (gC : M.mem G C) : M.MemberSubset G F :=
    fun q qG => (u q).mpr ⟨G,gC,qG⟩
  have cert G (gC : M.mem G C) := (fb_cert_iff_l M hS hX).mp ((valid G).mp gC).2
  refine ⟨F,⟨?_,?_,?_⟩⟩
  · intro q qF
    obtain_dep ⟨G,gC,qG⟩ := (u q).mp qF
    exact (cert G gC).1 q qG
  · rintro p s t ⟨q,tag,qF⟩
    obtain_dep ⟨G,gC,qG⟩ := (u q).mp qF
    obtain_dep ⟨left,right⟩ := (cert G gC).2 p s t ⟨q,tag,qG⟩
    exact ⟨match_mono_l M (join gC) false left,match_mono_l M (join gC) true right⟩
  · intro G sub sim q qG
    have qD := (cut q).mpr ⟨sub q qG,(live q).mpr ⟨G,qG,(fb_cert_iff_l M hS hX).mpr ⟨sub,sim⟩⟩⟩
    obtain_dep ⟨H,hW,h⟩ := cover q qD
    obtain_dep ⟨qH,c⟩ := (sat q H).mp h
    exact join ((valid H).mpr ⟨hW,c⟩) q qH

end Bounded

/-- 最大关系的反向匹配方程：把满足一步匹配的新三元组加入即可。 -/
theorem bisim_unfold_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b)
    (hU : ∀ F, ∃ S, M.IsUnionOf S F) {B R z S X F}
    (hX : Triple_carrier_d M B S X) (hF : Max_bisim_d M B R z X F)
    {p s t} (hp : M.mem p B) (hs : M.mem s S) (ht : M.mem t S) :
    Rel_d M F p s t ↔ Match_d M false B R z F p s t ∧ Match_d M true B R z F p t s := by
  refine ⟨hF.bisim p s t, fun h => ?_⟩
  obtain_dep ⟨q, hq⟩ := triple_exists_l M hE hP p s t
  have hqX := (hX q).mpr ⟨p, s, t, hp, hs, ht, hq⟩
  obtain_dep ⟨G, hG⟩ := set_insert_l M hP hU F q
  have hi r (hr : M.mem r F) : M.mem r G := (hG r).mpr (Or.inl hr)
  have hg : Bisim_d M B R z G := by
    rintro a b c ⟨r, hr, hrG⟩
    rcases (hG r).mp hrG with hrF | rfl
    · have k := hF.bisim a b c ⟨r, hr, hrF⟩
      exact ⟨match_mono_l M hi false k.1, match_mono_l M hi true k.2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hr hq
      exact ⟨match_mono_l M hi false h.1, match_mono_l M hi true h.2⟩
  have hb r (hr : M.mem r G) : M.mem r X :=
    ((hG r).mp hr).elim (hF.subset r) (fun e => e ▸ hqX)
  exact ⟨q, hq, hF.greatest G hb hg q ((hG q).mpr (Or.inr rfl))⟩

/-- 三元组关系限制到一个闭支撑；匹配到的子名称仍在同一支撑中。 -/
theorem bisim_restrict_l (kp : M.Models KP) {B R z S X F}
    (hS : Supp_d M B S) (hX : Triple_carrier_d M B S X) (hF : Bisim_d M B R z F) :
    ∃ G, (∀ q, M.mem q G ↔ M.mem q F ∧ M.mem q X) ∧ Bisim_d M B R z G := by
  obtain_dep ⟨G, hG⟩ := KP.intersection_exists_d kp F X
  refine ⟨G, hG, ?_⟩
  rintro p s t ⟨q, hq, hqG⟩
  obtain_dep ⟨hqF, hqX⟩ := (hG q).mp hqG
  obtain_dep ⟨p', s', t', hp, hs, ht, hq'⟩ := (hX q).mp hqX
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hq hq'
  have hm (k : Bool) {s t} (hs : M.mem s S) (ht : M.mem t S)
      (h : Match_d M k B R z F p s t) : Match_d M k B R z G p s t := by
    intro a b hab r hr hrb
    obtain_dep ⟨v, d, c, hv, hd, hvc, hvF⟩ := h a b hab r hr hrb
    have ha := (supp_entry_l M hS hs hab).1
    have hdS := (supp_entry_l M hS ht hd).1
    refine_pack ⟨v, d, c, hv, hd, hvc, ?_⟩
    cases k <;> obtain_dep ⟨w, hw, hwF⟩ := hvF
    · exact ⟨w, hw, (hG w).mpr ⟨hwF, (hX w).mpr ⟨v, a, d, hv.1, ha, hdS, hw⟩⟩⟩
    · exact ⟨w, hw, (hG w).mpr ⟨hwF, (hX w).mpr ⟨v, d, a, hv.1, hdS, ha, hw⟩⟩⟩
  have h := hF p s t ⟨q, hq, hqF⟩
  exact ⟨hm false hs ht h.1, hm true ht hs h.2⟩

/-- 任意闭支撑上的最大关系计算全局内部等号力迫；支撑选择不改变结果。 -/
theorem eq_force_local_l (kp : M.Models KP) {B R z S X F}
    (hS : Supp_d M B S) (hX : Triple_carrier_d M B S X) (hF : Max_bisim_d M B R z X F)
    {p s t} (hp : M.mem p B) (hs : M.mem s S) (ht : M.mem t S) :
    Eq_force_d M B R z p s t ↔ Rel_d M F p s t := by
  constructor
  · rintro ⟨_, G, hg, q, hq, hqG⟩
    obtain_dep ⟨H, hH, hh⟩ := bisim_restrict_l M kp hS hX hg
    have hi r (hr : M.mem r H) := ((hH r).mp hr).2
    exact ⟨q, hq, hF.greatest H hi hh q
      ((hH q).mpr ⟨hqG, (hX q).mpr ⟨p, s, t, hp, hs, ht, hq⟩⟩)⟩
  · exact fun h => ⟨hp, F, hF.bisim, h⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 内部原子力迫的递归方程

最大双模拟在任意闭支撑上计算同一个等号谓词。将局部关系换回这个谓词，
得到通常的稠密匹配递归；隶属力迫则是带权等号匹配的稠密闭包。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

noncomputable def Eq_match_d (k : Bool) (B R z p s t : M.Domain) : Prop :=
  ∀ a b, Entry_d M a b s → ∀ q, Below_d M B R z q p → Entry_d M q b R →
    ∃ r d c, Below_d M B R z r q ∧ Entry_d M d c t ∧ Entry_d M r c R ∧
      (if k then Eq_force_d M B R z r d a else Eq_force_d M B R z r a d)

set_predicate Mem_force_d / mem_force_m (B R z p s t) in M :=
  ⟪p ∈ B ∧ (∀ q, below_sat_l(B, R, z, q, p) → (∃ r a b, below_sat_l(B, R, z, r, q) ∧ entry_sat_l(a, b, t) ∧
    entry_sat_l(r, b, R) ∧ eq_force_sat_l(B, R, z, r, s, a)))⟫


private theorem match_local_l (kp : M.Models KP) {B R z S X F}
    (hS : Supp_d M B S) (hX : Triple_carrier_d M B S X) (hF : Max_bisim_d M B R z X F)
    (k : Bool) {p s t} (hs : M.mem s S) (ht : M.mem t S) :
    Match_d M k B R z F p s t ↔ Eq_match_d M k B R z p s t := by
  have he {r a d} (hr : M.mem r B) (ha : M.mem a S) (hd : M.mem d S) :
      (if k then Rel_d M F r d a else Rel_d M F r a d) ↔
      (if k then Eq_force_d M B R z r d a else Eq_force_d M B R z r a d) := by
    cases k
    · exact (eq_force_local_l M kp hS hX hF hr ha hd).symm
    · exact (eq_force_local_l M kp hS hX hF hr hd ha).symm
  constructor
  · intro h a b hab q hq hqb
    obtain_dep ⟨r, d, c, hr, hd, hrc, hF⟩ := h a b hab q hq hqb
    exact_pack ⟨r, d, c, hr, hd, hrc, (he hr.1 (supp_entry_l M hS hs hab).1
      (supp_entry_l M hS ht hd).1).mp hF⟩
  · intro h a b hab q hq hqb
    obtain_dep ⟨r, d, c, hr, hd, hrc, hE⟩ := h a b hab q hq hqb
    exact_pack ⟨r, d, c, hr, hd, hrc, (he hr.1 (supp_entry_l M hS hs hab).1
      (supp_entry_l M hS ht hd).1).mpr hE⟩

/-- 等号的双向递归方程由实际最大双模拟证明，不把该方程作为输入假设。 -/
theorem eq_force_unfold_weak_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {B R z p s t}
    (hs : Name_d M B s) (ht : Name_d M B t) : Eq_force_d M B R z p s t ↔
      M.mem p B ∧ Eq_match_d M false B R z p s t ∧ Eq_match_d M true B R z p t s := by
  obtain_dep ⟨S, hsS, htS, hS⟩ := name_support_l M (KP.exists_pair kp) (KP.exists_union kp) hs ht
  obtain_dep ⟨X, hX⟩ := triple_carrier_l M kp B S
  obtain_dep ⟨F, hF⟩ := bisim_max_support_l M kp sep (R := R) (z := z) hS hX
  have he hp : Eq_force_d M B R z p s t ↔
      Eq_match_d M false B R z p s t ∧ Eq_match_d M true B R z p t s :=
    (eq_force_local_l M kp hS hX hF hp hsS htS).trans
      ((bisim_unfold_l M kp.1 (KP.exists_pair kp) (KP.exists_union kp) hX hF hp hsS htS).trans
          (and_congr (match_local_l M kp hS hX hF false hsS htS)
            (match_local_l M kp hS hX hF true htS hsS)))
  exact ⟨fun h => ⟨h.1, (he h.1).mp h⟩, fun h => (he h.1).mpr h.2⟩

theorem eq_force_unfold_l (hZF : M.Models ZF) {B R z p s t}
    (hs : Name_d M B s) (ht : Name_d M B t) : Eq_force_d M B R z p s t ↔
      M.mem p B ∧ Eq_match_d M false B R z p s t ∧ Eq_match_d M true B R z p t s :=
  eq_force_unfold_weak_l M (ZF.modelsKP hZF) (ZF.separates_l hZF) hs ht

section Table
open SetTheory.InnerModel

set_predicate Fb_support_d / fb_support_m (B S) in M using (Extensional M) :=
  ⟪∀ t ∈ S, ∀ w ∈ t, ∃ s ∈ S, ∃ p ∈ B, kpair0_sat_l(w,s,p)⟫

theorem fb_support_delta_l {n} (B S : Term n) : (fb_support_m B S).IsDelta0 :=
  .forallMem _ (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))

theorem fb_support_iff_l {B S : M.Domain} : Fb_support_d M B S ↔ Supp_d M B S :=
  ⟨fun h t ht w hw => by
    obtain_dep ⟨s,hs,p,hp,e⟩ := h t ht w hw
    exact ⟨s,p,e,hs,hp⟩,
   fun h t ht w hw => by
    obtain_dep ⟨s,p,e,hs,hp⟩ := h t ht w hw
    exact ⟨s,hs,p,hp,e⟩⟩

variable (e : Extensional M) in
set_predicate Fb_eq_table_d / fb_eq_table_m (B R z S F) in M using e :=
  ⟪∀ p ∈ B, ∀ s ∈ S, ∀ t ∈ S, Fb_rel_d(F,p,s,t) ↔
    fb_match_sat_l[false](B,R,z,S,F,p,s,t) ∧ fb_match_sat_l[true](B,R,z,S,F,p,t,s)⟫

theorem fb_eq_table_delta_l {n} (B R z S F : Term n) : (fb_eq_table_m B R z S F).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.iff (fb_rel_delta_l ..)
    (.conj (fb_match_delta_l false ..) (fb_match_delta_l true ..)))))

/-- 闭支撑上的双向匹配方程有实际集合解。 -/
theorem fb_eq_table_exists_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {B R z S : M.Domain} (hS : Supp_d M B S) : ∃ F, Fb_eq_table_d M B R z S F := by
  obtain_dep ⟨X,hX⟩ := triple_carrier_l M kp B S
  obtain_dep ⟨F,hF⟩ := bisim_max_support_l M kp sep (R := R) (z := z) hS hX
  refine ⟨F,fun p hp s hs t ht => (fb_rel_iff_l M).trans ?_⟩
  exact (bisim_unfold_l M kp.1 (KP.exists_pair kp) (KP.exists_union kp) hX hF hp hs ht).trans
    (and_congr (fb_match_iff_l M false hS hs ht).symm (fb_match_iff_l M true hS ht hs).symm)

/-- 任何实际有界解都给出正确等号。唯一性沿首个名称的子名称归纳。 -/
theorem fb_eq_table_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {B R z S F : M.Domain}
    (hS : Supp_d M B S) (hF : Fb_eq_table_d M B R z S F)
    {s t p : M.Domain} (hs : M.mem s S) (ht : M.mem t S) (hp : M.mem p B) :
    Fb_rel_d M F p s t ↔ Eq_force_d M B R z p s t := by
  induction s using wf.transGen.induction generalizing t p with
  | h s ih =>
    refine (hF p hp s hs t ht).trans ((and_congr (fb_match_iff_l M false hS hs ht)
      (fb_match_iff_l M true hS ht hs)).trans ?_)
    refine (Iff.trans ?_ (eq_force_unfold_weak_l M kp sep ⟨S,hs,hS⟩ ⟨S,ht,hS⟩).symm)
    refine ⟨fun ⟨h,k⟩ => ⟨hp,?_,?_⟩,fun ⟨_,h,k⟩ => ⟨?_,?_⟩⟩
    · intro a b ab q hq qb
      obtain_dep ⟨r,d,c,hr,dc,rc,ad⟩ := h a b ab q hq qb
      exact_pack ⟨r,d,c,hr,dc,rc,(ih a (entry_descent_l M ab) (supp_entry_l M hS hs ab).1
        (supp_entry_l M hS ht dc).1 hr.1).mp ((fb_rel_iff_l M).mpr ad)⟩
    · intro a b ab q hq qb
      obtain_dep ⟨r,d,c,hr,dc,rc,da⟩ := k a b ab q hq qb
      exact_pack ⟨r,d,c,hr,dc,rc,(ih d (entry_descent_l M dc) (supp_entry_l M hS hs dc).1
        (supp_entry_l M hS ht ab).1 hr.1).mp ((fb_rel_iff_l M).mpr da)⟩
    · intro a b ab q hq qb
      obtain_dep ⟨r,d,c,hr,dc,rc,ad⟩ := h a b ab q hq qb
      exact_pack ⟨r,d,c,hr,dc,rc,(fb_rel_iff_l M).mp ((ih a (entry_descent_l M ab)
        (supp_entry_l M hS hs ab).1 (supp_entry_l M hS ht dc).1 hr.1).mpr ad)⟩
    · intro a b ab q hq qb
      obtain_dep ⟨r,d,c,hr,dc,rc,da⟩ := k a b ab q hq qb
      exact_pack ⟨r,d,c,hr,dc,rc,(fb_rel_iff_l M).mp ((ih d (entry_descent_l M dc)
        (supp_entry_l M hS hs dc).1 (supp_entry_l M hS ht ab).1 hr.1).mpr da)⟩

variable (e : Extensional M) in
set_predicate Fb_mem_d / fb_mem_m (B R z S F p s t) in M using e :=
  ⟪p ∈ B ∧ ∀ q ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) → rd_entry0_sat_l(q,p,R) →
    ∃ r ∈ B, ∃ a ∈ S, ∃ b ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ rd_entry0_sat_l(r,q,R) ∧
      rd_entry0_sat_l(a,b,t) ∧ rd_entry0_sat_l(r,b,R) ∧ Fb_rel_d(F,r,s,a)⟫

theorem fb_mem_delta_l {n} (B R z S F p s t : Term n) : (fb_mem_m B R z S F p s t).IsDelta0 :=
  .conj (.mem ..) (.forallMem _ (.imp (.neg (.atom ..)) (.imp (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (.neg (.atom ..)) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (fb_rel_delta_l ..)))))))))))

theorem fb_mem_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {B R z S F : M.Domain}
    (hS : Supp_d M B S) (hF : Fb_eq_table_d M B R z S F)
    {s t p : M.Domain} (hs : M.mem s S) (ht : M.mem t S) :
    Fb_mem_d M B R z S F p s t ↔ Mem_force_d M B R z p s t := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · intro q hq
    obtain_dep ⟨r,hr,a,ha,b,hb,rz,rq,ab,rb,sa⟩ := h.2 q hq.1 hq.2.1 hq.2.2
    exact_pack ⟨r,a,b,⟨hr,rz,rq⟩,ab,rb,(fb_eq_table_read_l M kp sep wf hS hF hs ha hr).mp sa⟩
  · intro q hq qz qp
    obtain_dep ⟨r,a,b,hr,ab,rb,sa⟩ := h.2 q ⟨hq,qz,qp⟩
    obtain_dep ⟨ha,hb⟩ := supp_entry_l M hS ht ab
    exact_pack ⟨r,hr.1,a,ha,b,hb,hr.2.1,hr.2.2,ab,rb,(fb_eq_table_read_l M kp sep wf hS hF hs ha hr.1).mpr sa⟩

end Table

/-- 原子真值是条件集内的实际可定义子集。 -/
theorem eq_force_set_l (hZF : M.Models ZF) (B R z s t : M.Domain) :
    ∃ E, ∀ p, M.mem p E ↔ Eq_force_d M B R z p s t := by
  let ρ : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push s).push t
  let φ : UnarySchema 5 :=
    { code := closedₛ eq_force_m (.bound 5) (.bound 4) (.bound 3) (.bound 0) (.bound 2) (.bound 1) }
  obtain_dep ⟨E, hE⟩ := ZF.separation_exists_d hZF φ ρ B
  refine ⟨E, fun p => (hE p).trans ?_⟩
  have h := eq_force_sat_l M hZF.1 (ρ.push p) (.bound 5) (.bound 4) (.bound 3)
    (.bound 0) (.bound 2) (.bound 1)
  exact (and_congr_right fun _ => h).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩

end YesMetaZFC.Model.Forcing.Internal
