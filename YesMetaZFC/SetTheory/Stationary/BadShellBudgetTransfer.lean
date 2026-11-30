import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget
import YesMetaZFC.SetTheory.Stationary.BadShellCommonBudget
import YesMetaZFC.SetTheory.Stationary.BadShellWindow
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 实际坏壳预算在带谓词强嵌入下的运输 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

-- 标签 t 的第 n 截面编码任务图在 n 处的值，即使该值本身不在 Vδ 中。
private theorem bh_tag_exists_l (hZF : M.Models ZF) {δ X t F : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ X) (limit : M.IsLimitOrdinal δ)
    (ht : M.mem t X) :
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ G, M.MemberSubset G X ∧ ∀ n b, M.mem n X →
      (Wd_budget_d G t n b ↔ M.mem b X ∧ ∃ D, M.PairMember I n D F ∧ M.mem b D) := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE (.existsE (.existsE (.existsE
      (.conj (kpair0_m (.bound 4) (.bound 6) (.bound 3))
        (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
          (.conj (Formula.orderedPairMem kpair_convention_l (.bound 2) .newest (.bound 5))
            (.mem (.bound 1) .newest))))))) }
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => t),fun _ => t⟩
  obtain ⟨G,sep⟩ := ZF.separation_exists_d hZF φ ρ X
  have read p : M.mem p G ↔ M.mem p X ∧ ∃ q n b D,
      KPair_d M p t q ∧ KPair_d M q n b ∧ M.PairMember I n D F ∧ M.mem b D := by
    simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair0_sat_l hZF.1, Formula.satisfies_orderedPairMem_iff I] at sep
    exact sep p
  refine ⟨G,fun p hp => ((read p).mp hp).1,fun n b hn => ?_⟩
  constructor
  · rintro ⟨p,q,hp,hpq,hqb⟩
    obtain ⟨hpX,r,i,c,D,hpr,hic,edge,hc⟩ := (read p).mp hp
    have hr := (kpair_injective_l M hpq hpr).2
    subst r
    obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M hqb hic
    subst i
    subst c
    exact ⟨(KPair_d.mem_l M hqb (v_transitive_l I rank)
      (KPair_d.mem_l M hpq (v_transitive_l I rank) hpX).2).2,D,edge,hc⟩
  · rintro ⟨hb,D,edge,hD⟩
    obtain ⟨q,hq⟩ := I.total n b
    obtain ⟨p,hp⟩ := I.total t q
    exact ⟨p,q,(read p).mpr ⟨wd_pair_mem_l hZF rank limit ht (wd_pair_mem_l hZF rank limit hn hb hq) hp,
      q,n,b,D,hp,hq,edge,hD⟩,hp,hq⟩

private def bh_pure_m {n} (φ : Formula 1 n) : Formula 1 n :=
  spred_core_l (source_core_l φ)

private theorem bh_pure_closed_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) :
    (bh_pure_m φ).FreeClosed := spred_core_closed_l _ (source_core_closed_l _ hφ)

private theorem bh_pure_sat_l (hZF : M.Models ZF) {X A c R : M.Domain}
    (h : Spred_d (kp_pair_l (ZF.modelsKP hZF)) c X A R)
    (nn : Nonempty {x // M.mem x X}) {n} (φ : Formula 1 n)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) h.1.2.1) n) :
    Formula.satisfies ρ (bh_pure_m φ) ↔ Formula.satisfies
      (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l X nn) n) φ :=
  let η : Env (rt_model_l X nn) n := ⟨ρ.bound, ρ.free⟩
  (spred_core_sat_l _ (ZF.modelsKP hZF) h nn _ η).trans (source_core_sat_l φ η)

section
private theorem bh_power_closed_l : (Formula.isPowerSet (.bound 0 : Term 2) (.bound 1)).FreeClosed := by
  simp -implicitDefEqProofs [Formula.isPowerSet, Definitional.Formula.FreeClosed]

attribute [local simp] bh_pure_closed_l bh_power_closed_l wd_budget_m_freeClosed

private theorem bh_pure_bind_sat_l {n k} (φ : {body : Formula 1 n // body.FreeClosed})
    (ρ : Env M k) (o : Term k) (v : Fin n → Term k) :
    Formula.satisfies ρ ((bh_pure_m φ.val).bind v) ↔
      Formula.satisfies (⟨fun i => (v i).eval ρ, fun _ => o.eval ρ⟩ : Env M n) (bh_pure_m φ.val) :=
  Formula.satisfies_bind_closed_l ⟨bh_pure_m φ.val, bh_pure_closed_l _ φ.property⟩ ρ o v

private def bh_budget_body_l : {φ : Formula 1 3 // φ.FreeClosed} :=
  ⟨wd_budget_m (.bound 0) (.bound 1) (.bound 2), wd_budget_m_freeClosed _ _ _ rfl rfl rfl⟩

attribute [local simp] bh_budget_body_l

set_option maxHeartbeats 700000 in
private set_predicate Bh_budget_fields_d / bh_budget_source_m (ω t z) bound in M
    satisfies bh_budget_source_read_l :=
  ⟪∀ n, bh_pure_bind_sat_l[⟨(.mem (.bound 0) (.bound 1) : Formula 1 2), ⟨rfl, rfl⟩⟩] (ω, rowₛ[n,ω]) →
    ∀ β γ K W U E B S,
    (Formula.satisfies_bind_closed_l[bh_budget_body_l] (z, rowₛ[z,β,γ]) ∧
      bh_pure_bind_sat_l[⟨v_sigma_m (.bound 1) (.newest : Term 2), v_sigma_m_freeClosed _ _ rfl rfl⟩]
        (ω, consₛ(K,constₛ(1,β))) ∧
      bh_pure_bind_sat_l[⟨v_sigma_m (.bound 1) (.newest : Term 2), v_sigma_m_freeClosed _ _ rfl rfl⟩]
        (ω, consₛ(W,constₛ(1,γ))) ∧
      bh_pure_bind_sat_l[⟨Formula.isPowerSet (.bound 0 : Term 2) (.bound 1), bh_power_closed_l⟩] (ω, rowₛ[U,K]) ∧
      (∀ x, bh_pure_bind_sat_l[⟨(.mem (.bound 0) (.bound 1) : Formula 1 2), ⟨rfl, rfl⟩⟩] (ω, rowₛ[x,E]) ↔
        bh_pure_bind_sat_l[⟨(.mem (.bound 0) (.bound 1) : Formula 1 2), ⟨rfl, rfl⟩⟩] (ω, rowₛ[x,K]) ∧
        Formula.satisfies_bind_closed_l[bh_budget_body_l] (t, rowₛ[t,n,x])) ∧
      bh_pure_bind_sat_l[⟨bh_badset_m (𝒞 := kpair_convention_l) (.bound 0 : Term 6) (.bound 1) (.bound 2)
          (.bound 3) (.bound 4) (.bound 5), bh_badset_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩]
        (ω, rowₛ[ω,β,K,U,E,B]) ∧
      bh_pure_bind_sat_l[⟨cs_stationary_m (𝒞 := kpair_convention_l) (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3),
          cs_stationary_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (ω, rowₛ[ω,U,S,B])) →
    ∃ b c, Formula.satisfies_bind_closed_l[bh_budget_body_l] (t, rowₛ[t,n,b]) ∧
      bh_pure_bind_sat_l[⟨ct_cond_m (𝒞 := kpair_convention_l) (.bound 0 : Term 3) (.bound 1) (.bound 2),
          ct_cond_m_freeClosed _ _ _ rfl rfl rfl⟩] (ω, rowₛ[ω,W,b]) ∧
      bh_pure_bind_sat_l[⟨ct_cond_m (𝒞 := kpair_convention_l) (.bound 0 : Term 3) (.bound 1) (.bound 2),
          ct_cond_m_freeClosed _ _ _ rfl rfl rfl⟩] (ω, rowₛ[ω,W,c]) ∧
      bh_pure_bind_sat_l[⟨ft_le_m (.bound 0 : Term 2) (.bound 1), ft_le_m_freeClosed _ _ rfl rfl⟩] (ω, rowₛ[c,B]) ∧
      bh_pure_bind_sat_l[⟨ft_le_m (.bound 0 : Term 2) (.bound 1), ft_le_m_freeClosed _ _ rfl rfl⟩] (ω, rowₛ[c,b])⟫

end

private theorem bh_budget_source_closed_l : bh_budget_source_m.FreeClosed := bh_budget_source_m_freeClosed

private def Bh_budget_native_d (_hZF : M.Models ZF) {X : M.Domain}
    (nn : Nonempty {x // M.mem x X}) (native : (rt_model_l X nn).Models ZF)
    (A : M.Domain) (z t ω : (rt_model_l X nn).Domain) : Prop :=
  let 𝒩 := rt_model_l X nn
  let J := kp_pair_l (ZF.modelsKP native)
  ∀ n : 𝒩.Domain, 𝒩.mem n ω →
  ∀ β γ K W U E B S : 𝒩.Domain,
    Wd_budget_d A z.val β.val γ.val →
    (Formula.satisfies (⟨Fin.cases K (fun _ => β),fun _ => ω⟩ : Env 𝒩 2) (v_sigma_m (.bound 1) .newest)) →
    (Formula.satisfies (⟨Fin.cases W (fun _ => γ),fun _ => ω⟩ : Env 𝒩 2) (v_sigma_m (.bound 1) .newest)) →
    𝒩.IsPowerSetOf U K →
    (∀ x : 𝒩.Domain, 𝒩.mem x E ↔ 𝒩.mem x K ∧ Wd_budget_d A t.val n.val x.val) →
    Bh_badset_d J ω β K U E B →
    Cs_stationary_d J ω U S B →
    ∃ b c : 𝒩.Domain, Wd_budget_d A t.val n.val b.val ∧ Ct_cond_d J ω W b ∧
      Ct_cond_d J ω W c ∧ Ft_le_d (M := 𝒩) c B ∧ Ft_le_d (M := 𝒩) c b

set_option maxHeartbeats 700000 in
private theorem bh_budget_source_sat_l (hZF : M.Models ZF) {X A d R : M.Domain}
    (hX : M.TransitiveSet X) (h : Spred_d (kp_pair_l (ZF.modelsKP hZF)) d X A R)
    (nn : Nonempty {x // M.mem x X}) (native : (rt_model_l X nn).Models ZF)
    (z t ω : (rt_model_l X nn).Domain) :
    Formula.satisfies
      (⟨Fin.cases ω (Fin.cases t (fun _ => z)),fun _ => ω⟩ :
        Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) h.1.2.1) 3) bh_budget_source_m ↔
      Bh_budget_native_d hZF nn native A z t ω := by
  let J := kp_pair_l (ZF.modelsKP native)
  rw [bh_budget_source_read_l, Bh_budget_fields_d, Bh_budget_native_d]
  simp only [bh_budget_body_l, bh_pure_sat_l hZF h nn, wd_budget_sat_l hZF hX h,
    Formula.satisfies_mem_iff, Formula.satisfies_isPowerSet_iff,
    bh_badset_sat_l J native.1, cs_stationary_sat_l J native.1, ct_cond_sat_l J native.1, ft_le_sat_l]
  constructor
  · intro h n hn β γ K W U E B S hβ hK hW hU hE hB hS
    exact h n hn β γ K W U E B S ⟨hβ,hK,hW,hU,hE,hB,hS⟩
  · intro h n hn β γ K W U E B S a
    exact h n hn β γ K W U E B S a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2

/-- 第二标签定义的交迹沿谓词嵌入运输到所有目标坐标。 -/
private theorem bh_tag_trace_l (hZF : M.Models ZF) {ω X A N B i t n K K' E E' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hN : M.TransitiveSet N)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A N B i)
    (it : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) t t i)
    (in₀ : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) n n i)
    (ik : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) K K' i)
    (ie : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) E E' i)
    (trace : ∀ x, M.mem x E ↔ M.mem x K ∧ Wd_budget_d A t n x) :
    ∀ y, M.mem y E' ↔ M.mem y K' ∧ Wd_budget_d B t n y := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨_,_,_,_,hx,hy,j⟩ := emb
  let nx : Nonempty {x // M.mem x X} := ⟨⟨t,j.1.1.input_mem_of_pairMember it⟩⟩
  let ny : Nonempty {x // M.mem x N} := ⟨⟨t,j.1.1.output_mem_of_pairMember it⟩⟩
  let φ : Formula 1 4 := .forallE (.iff (bh_pure_m (.mem .newest (.bound 1)))
    (.conj (bh_pure_m (.mem .newest (.bound 2))) (wd_budget_m (.bound 4) (.bound 3) .newest)))
  have closed : φ.FreeClosed := ⟨bh_pure_closed_l _ ⟨rfl,rfl⟩,bh_pure_closed_l _ ⟨rfl,rfl⟩,
    wd_budget_m_freeClosed _ _ _ rfl rfl rfl⟩
  let ρ : Env (rt_model_l X nx) 4 := ⟨Fin.cases ⟨E,j.1.1.input_mem_of_pairMember ie⟩
    (Fin.cases ⟨K,j.1.1.input_mem_of_pairMember ik⟩ (Fin.cases ⟨n,j.1.1.input_mem_of_pairMember in₀⟩ (fun _ => ⟨t,j.1.1.input_mem_of_pairMember it⟩))),
      fun _ => ⟨t,j.1.1.input_mem_of_pairMember it⟩⟩
  let η : Env (rt_model_l N ny) 4 := ⟨Fin.cases ⟨E',j.1.1.output_mem_of_pairMember ie⟩
    (Fin.cases ⟨K',j.1.1.output_mem_of_pairMember ik⟩ (Fin.cases ⟨n,j.1.1.output_mem_of_pairMember in₀⟩ (fun _ => ⟨t,j.1.1.output_mem_of_pairMember it⟩))),
      fun _ => ⟨t,j.1.1.output_mem_of_pairMember it⟩⟩
  have tr := smap_source_l I hZF hω hx.1 hy.1 j φ closed
    ⟨ρ.bound,ρ.free⟩ ⟨η.bound,η.free⟩ (Fin.cases ie (Fin.cases ik (Fin.cases in₀ (fun _ => it))))
  simp only [schema_read, φ, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_conj_iff,
    wd_budget_sat_l hZF hX hx, wd_budget_sat_l hZF hN hy, bh_pure_sat_l hZF hx nx, bh_pure_sat_l hZF hy ny,
    Formula.satisfies_mem_iff] at tr
  have target := tr.mp (fun x => trace x.val)
  intro y
  constructor
  · intro hy
    exact (target ⟨y,hN E' (j.1.1.output_mem_of_pairMember ie) y hy⟩).mp hy
  · rintro ⟨hK,hB⟩
    exact (target ⟨y,hN K' (j.1.1.output_mem_of_pairMember ik) y hK⟩).mpr ⟨hK,hB⟩
set_option maxHeartbeats 500000 in
private theorem bh_budget_native_source_l (hZFC : M.Models ZFC) {δ X f A F J z t ω a : M.Domain}
    (hω : M.IsOmega ω) (hωX : M.mem ω X) (hz : M.mem z X) (ht : M.mem t X)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ X)
    (limit : M.IsLimitOrdinal δ)
    (graph : ∀ β γ, Wd_budget_d A z β γ ↔ Rd_entry_d β γ f)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F ω J)
    (family : ∀ n b, M.mem n ω → (Wd_budget_d A t n b ↔ M.mem b X ∧
      ∃ D, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) n D F ∧ M.mem b D))
    (hf : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
      M.IsSetFunctionFromTo I f δ δ)
    (spec : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
      ∀ β γ, M.PairMember I β γ f →
        M.mem β γ ∧ ∃ W, V_d I γ W ∧ M.mem a W ∧
          ∀ n D, M.PairMember I n D F → Bh_budget_window_d I ω β X D W)
    (nn : Nonempty {x // M.mem x X}) (native : (rt_model_l X nn).Models ZF) :
    Bh_budget_native_d (ZFC.models_zf_l hZFC) nn native A ⟨z,hz⟩ ⟨t,ht⟩ ⟨ω,hωX⟩ := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  let 𝒩 := rt_model_l X nn
  let w : 𝒩.Domain := ⟨ω,hωX⟩
  let tr := v_transitive_l I rank
  let cover : M.MemberSubset X X := fun _ h => h
  intro n hn β γ K W U E B S edge kRank wRank power inter bad stat
  obtain ⟨D,_,hD⟩ := fn.2.2 n.val hn
  have row b : Wd_budget_d A t n.val b ↔ M.mem b X ∧ M.mem b D := by
    refine (family n.val b hn).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨E,hE,hb⟩
      exact (fn.1.2 n.val E D hE hD) ▸ hb
    · exact fun hb => ⟨D,hD,hb⟩
  have pair := (graph β.val γ.val).mp edge
  have βδ := hf.input_mem_of_pairMember pair
  have γδ := hf.output_mem_of_pairMember pair
  have res := spec β.val γ.val pair
  let ρK : Env 𝒩 2 := ⟨Fin.cases K (fun _ => β),fun _ => w⟩
  have kR := (cw_rank_absolute_l hZF limit rank cover tr nn ρK (.bound 1) .newest βδ).mp kRank
  let ρW : Env 𝒩 2 := ⟨Fin.cases W (fun _ => γ),fun _ => w⟩
  have wR := (cw_rank_absolute_l hZF limit rank cover tr nn ρW (.bound 1) .newest γδ).mp wRank
  have actualPower : M.IsPowerSetOf U.val K.val := by
    intro p
    constructor
    · intro hp
      exact (rt_member_subset_l tr nn ⟨p,tr U.val U.property p hp⟩ K).mp ((power _).mp hp)
    · intro hp
      exact (power ⟨p,v_subset_mem_l I rank K.property hp⟩).mpr
        ((rt_member_subset_l tr nn _ K).mpr hp)
  have actualInter : Sp_inter_d D K.val E.val := by
    intro x
    constructor
    · intro hx
      have e := (inter ⟨x,tr E.val E.property x hx⟩).mp hx
      exact ⟨e.1,((row x).mp e.2).2⟩
    · rintro ⟨hx,hD⟩
      have hX := tr K.val K.property x hx
      exact (inter ⟨x,hX⟩).mpr ⟨hx,(row x).mpr ⟨hX,hD⟩⟩
  have actualBad := (bh_badset_native_l hZF tr nn native limit rank cover w β K U E B
    hω hωX (limit.1.mem βδ) β.property U.property).mp bad
  let ρ : Env 𝒩 4 := ⟨Fin.cases B (Fin.cases S (Fin.cases U (fun _ => w))),fun _ => w⟩
  let J := kp_pair_l (ZF.modelsKP native)
  have actualStat := (cw_countable_stationary_l hZF limit rank cover tr nn hω hωX ρ
    (.bound 3) (.bound 2) (.bound 1) .newest rfl U.property).mp
      ((cs_stationary_sat_l J native.1 ρ ..).mpr stat)
  obtain ⟨_,T,hT,_,budget⟩ := res
  have eq := ZF.v_unique_l I hZF hT wR
  subst T
  obtain ⟨b,c,hb,hc,hD,cb,cc,ca,cle⟩ := budget n.val D hD K.val U.val E.val B.val S.val kR actualPower actualInter actualBad actualStat.1
  let b' : 𝒩.Domain := ⟨b,cb.1.1⟩
  let c' : 𝒩.Domain := ⟨c,cc.1.1⟩
  exact ⟨b',c',(row b).mpr ⟨cb.1.1,hD⟩,
    (ct_cond_native_l hZF tr nn native limit rank cover w W b' hω hωX cb.1.1).mpr
      ⟨⟨hb,cb.1.2⟩,cb.2⟩,
    (ct_cond_native_l hZF tr nn native limit rank cover w W c' hω hωX cc.1.1).mpr
      ⟨⟨hc,cc.1.2⟩,cc.2⟩,
    (ct_le_native_l hZF tr nn native c' B).mpr ca,
    (ct_le_native_l hZF tr nn native c' b').mpr cle⟩

private theorem bh_tag_read_l (hZF : M.Models ZF) {A F X z t n b : M.Domain}
    (other : ∀ p, (¬ ∃ q, KPair_d M p z q) → (M.mem p A ↔ M.mem p X ∧ M.mem p F))
    (hF : M.MemberSubset F X) (hne : t ≠ z) :
    Wd_budget_d A t n b ↔ Wd_budget_d F t n b := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨q,hq⟩ := I.total n b
  obtain ⟨p,hp⟩ := I.total t q
  have ne : ¬ ∃ q, KPair_d M p z q := fun ⟨_,h⟩ => hne (kpair_injective_l M hp h).1
  have read := wd_budget_code_l hZF.1 hp hq
  exact (read A).trans ((other p ne).trans
    ((and_iff_right_of_imp (hF p)).trans (read F).symm))

set_option maxHeartbeats 700000 in
/-- 同一实际强嵌入产生有界共同加强；结论保留该嵌入供捕获壳的反证使用。 -/
theorem bh_woodin_budget_l (hZFC : M.Models ZFC) {δ X ω F J a : M.Domain}
    (hω : M.IsOmega ω)
    (hd : Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ)
    (hX : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ X)
    (ha : M.mem a X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) F ω J)
    (tasks : let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
      ∀ n D, M.PairMember I n D F → Ct_predense_d I ω X D) :
    let hZF := ZFC.models_zf_l hZFC
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ κ γ A, M.mem κ δ ∧ M.mem κ γ ∧ M.mem γ δ ∧
      (∀ K, V_d I κ K → M.mem a K) ∧
      ∀ ν, M.mem ν δ → ∃ L R V N S B i k,
        M.mem L δ ∧ M.mem ν L ∧ M.mem γ L ∧ M.IsRegularCardinal I L ∧ V_d I L V ∧
        Wd_closed_strength_d hZF ω κ L X R A V N S B i k ∧
        ∀ n D, M.PairMember I n D F →
        ∀ K U E C T W K' E', V_d I κ K → M.IsPowerSetOf U K → Sp_inter_d D K E →
          Bh_badset_d I ω κ K U E C → Cs_stationary_d I ω U T C → V_d I γ W →
          M.PairMember I K K' i → M.PairMember I E E' i → M.MemberSubset V K' →
          ∃ b c, M.mem b D ∧ M.mem b E' ∧ Ct_cond_d I ω W b ∧ Ct_cond_d I ω W c ∧
            Ft_le_d (M := M) c C ∧ Ft_le_d (M := M) c b := by
  let hZF := ZFC.models_zf_l hZFC
  let I := kp_pair_l (ZF.modelsKP hZF)
  have hd' := hd
  obtain ⟨ω₀,_,hω₀,hωδ,rδ,_,_,_⟩ := hd
  have eq := hZF.1.eq_of_same_members ω₀ ω (fun x => ⟨hω₀.2 ω hω.1 x,hω.2 ω₀ hω₀.1 x⟩)
  subst ω₀
  have hδ := rδ.isLimitOrdinal
  have hωX := ZF.v_ordinal_mem_l I hZF hX hωδ
  obtain ⟨f,hf,spec⟩ := bh_common_budget_l I hZFC hω hωδ rδ hX ha fn tasks
  obtain ⟨t,ht,htω⟩ := hω.exists_ordinalOne_mem
  have htX := (v_transitive_l I hX) ω hωX t htω
  obtain ⟨G,hG,tag⟩ := bh_tag_exists_l hZF (F := F) hX hδ htX
  obtain ⟨w,Y,z,A,κ,γ,hw,hY,hz,_,graph,other,hκ,eγ,closed,strong⟩ := woodin_budget_l hZFC hd' hf G
  have ew := hZF.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω hω.1 x,hω.2 w hw.1 x⟩)
  have eY := ZF.v_unique_l I hZF hY hX
  subst w
  subst Y
  have γδ := hf.output_mem_of_pairMember eγ
  have edge := spec κ γ eγ
  have aκ K (hK : V_d I κ K) : M.mem a K := by
    obtain ⟨L,R,V,N,S,B,i,k,_,_,_,_,_,_,_,strong₀,_⟩ := strong ω hωδ
    have ωκ := ed_critical_omega_l I hZF hω strong₀.embedding (v_transitive_l I hX)
      strong₀.transitive strong₀.critical
    obtain ⟨e,_,heω⟩ := hω.1.1
    have eκ := strong₀.critical.ordinal.transitive ω ωκ e heω
    have eδ := hδ.1.transitive κ hκ e eκ
    obtain ⟨v,_,hev⟩ := hf.2.2 e eδ
    obtain ⟨_,W,hW,haW,_⟩ := spec e v hev
    exact ZF.v_mono_l I hZF hW hK (strong₀.critical.ordinal.transitive v (closed e v eκ hev)) a haW
  refine ⟨κ,γ,A,hκ,edge.1,γδ,aκ,fun ν hν => ?_⟩
  obtain ⟨L,R,V,N,S,B,i,k,hLδ,κL,νL,γL,rL,_,rank,h,readγ⟩ := strong ν hν
  refine ⟨L,R,V,N,S,B,i,k,hLδ,νL,γL,rL,rank,h,?_⟩
  have tx := v_transitive_l I hX
  have tn := h.transitive
  have ωκ := ed_critical_omega_l I hZF hω h.embedding tx tn h.critical
  have ωL := rL.isLimitOrdinal.1.transitive κ κL ω ωκ
  have hωV := ZF.v_ordinal_mem_l I hZF rank ωL
  have htκ := h.critical.ordinal.transitive ω ωκ t htω
  have hzω : M.mem z ω := by
    obtain ⟨e,he,heω⟩ := hω.1.1
    exact (hZF.1.eq_of_same_members e z (fun x => iff_of_false (he x) (hz x))) ▸ heω
  have hzκ := h.critical.ordinal.transitive ω ωκ z hzω
  have hzt : t ≠ z := fun eq => by obtain ⟨e,_,he⟩ := ht; exact hz e (eq ▸ (he e).mpr (Or.inr (fun _ => Iff.rfl)))
  have htV := ZF.v_ordinal_mem_l I hZF rank (rL.isLimitOrdinal.1.transitive κ κL t htκ)
  have hzX := tx ω hωX z hzω
  have jω := h.critical.fixed ω ωκ
  have jz := h.critical.fixed z hzκ
  have jt := h.critical.fixed t htκ
  obtain ⟨_,_,sx,sy,_,Zx,Zy⟩ := h.models
  obtain ⟨_,_,_,_,hx,hy,ji⟩ := h.embedding
  let nx : Nonempty {x // M.mem x X} := ⟨⟨ω,hωX⟩⟩
  let ny : Nonempty {x // M.mem x N} := ⟨⟨ω,h.omega_mem⟩⟩
  have sourceZF := ZFC.models_zf_l (Zx.membership_l I hZF hω sx nx)
  have targetZF := ZFC.models_zf_l (Zy.membership_l I hZF hω sy ny)
  let wx : (rt_model_l X nx).Domain := ⟨ω,hωX⟩
  let wy : (rt_model_l N ny).Domain := ⟨ω,h.omega_mem⟩
  let zx : (rt_model_l X nx).Domain := ⟨z,hzX⟩
  let zy : (rt_model_l N ny).Domain := ⟨z,ji.1.1.output_mem_of_pairMember jz⟩
  let tx' : (rt_model_l X nx).Domain := ⟨t,htX⟩
  let ty : (rt_model_l N ny).Domain := ⟨t,h.cover t htV⟩
  have source := bh_budget_native_source_l hZFC hω hωX hzX htX hX hδ graph
    fn (fun n b hn => (bh_tag_read_l hZF other hG hzt).trans (tag n b (tx ω hωX n hn)))
    hf spec nx sourceZF
  have transfer := smap_source_l I hZF hω hx.1 hy.1 ji bh_budget_source_m bh_budget_source_closed_l
    ⟨Fin.cases wx (Fin.cases tx' (fun _ => zx)),fun _ => wx⟩
    ⟨Fin.cases wy (Fin.cases ty (fun _ => zy)),fun _ => wy⟩
    (Fin.cases jω (Fin.cases jt (fun _ => jz)))
  have target := (bh_budget_source_sat_l hZF tn hy ny targetZF zy ty wy).mp
    (transfer.mp ((bh_budget_source_sat_l hZF tx hx nx sourceZF zx tx' wx).mpr source))
  intro n D hD K U E C T W Kᵢ Eᵢ hK hU hE hC stat hW ik ie coverK
  have hn := fn.input_mem_of_pairMember hD
  have hnκ := h.critical.ordinal.transitive ω ωκ n hn
  have hnV := (v_transitive_l I rank) ω hωV n hn
  have jn := h.critical.fixed n hnκ
  have row b : Wd_budget_d G t n b ↔ M.mem b X ∧ M.mem b D := by
    refine (tag n b (tx ω hωX n hn)).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨E,hE,hb⟩
      exact (fn.1.2 n E D hE hD) ▸ hb
    · exact fun hb => ⟨D,hD,hb⟩
  have lim := rL.isLimitOrdinal
  have hκV := ZF.v_ordinal_mem_l I hZF rank κL
  have hKV := ZF.v_mem_l I hZF hK rank κL
  have hWV := ZF.v_mem_l I hZF hW rank γL
  have hUV := v_power_mem_l I rank lim hKV hU
  have hEV := v_subset_mem_l I rank hKV (fun x hx => ((hE x).mp hx).1)
  have hCV := hC.rank_l I hZF lim rank hUV
  have hTV := ZF.v_fseq_mem_l I hZF rank lim hω hωV hUV stat.1.1
  let lift (x) (hx : M.mem x V) : (rt_model_l N ny).Domain := ⟨x,h.cover x hx⟩
  let κ' := lift κ hκV
  let γ' := lift γ (ZF.v_ordinal_mem_l I hZF rank γL)
  let K' := lift K hKV
  let W' := lift W hWV
  let U' := lift U hUV
  let E' := lift E hEV
  let C' := lift C hCV
  let T' := lift T hTV
  let ρK : Env (rt_model_l N ny) 2 := ⟨Fin.cases K' (fun _ => κ'),fun _ => wy⟩
  have kTruth := (cw_rank_absolute_l hZF lim rank h.cover tn ny ρK (.bound 1) .newest κL).mpr hK
  let ρW : Env (rt_model_l N ny) 2 := ⟨Fin.cases W' (fun _ => γ'),fun _ => wy⟩
  have wTruth := (cw_rank_absolute_l hZF lim rank h.cover tn ny ρW (.bound 1) .newest γL).mpr hW
  have powTruth : (rt_model_l N ny).IsPowerSetOf U' K' := fun p =>
    (hU p.val).trans (rt_member_subset_l tn ny p K').symm
  have read {b : M.Domain} (hb : M.mem b V) : Wd_budget_d B t n b ↔ M.mem b D := by
    have sub := ZF.v_mono_l I hZF rank hX (hδ.1.transitive L hLδ)
    exact (wd_budget_other_entry_l hZF hX hLδ rank lim h other hzt htV hnV hb).trans
      ((row b).trans ⟨And.right,fun hD => ⟨sub b hb,hD⟩⟩)
  have interTruth : ∀ x : (rt_model_l N ny).Domain,
      M.mem x.val E ↔ M.mem x.val K ∧ Wd_budget_d B t n x.val := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxK,hxD⟩ := (hE x.val).mp hx
      exact ⟨hxK,(read ((v_transitive_l I rank) K hKV x.val hxK)).mpr hxD⟩
    · rintro ⟨hx,ht⟩
      exact (hE x.val).mpr ⟨hx,(read ((v_transitive_l I rank) K hKV x.val hx)).mp ht⟩
  have badTruth := (bh_badset_native_l hZF tn ny targetZF lim rank h.cover wy κ' K' U' E' C'
    hω hωV h.critical.ordinal hκV hUV).mpr hC
  let ρ : Env (rt_model_l N ny) 4 := ⟨Fin.cases C' (Fin.cases T' (Fin.cases U' (fun _ => wy))),fun _ => wy⟩
  let J := kp_pair_l (ZF.modelsKP targetZF)
  have statTruth := (cs_stationary_sat_l J targetZF.1 ρ (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((cw_countable_stationary_l hZF lim rank h.cover tn ny hω hωV ρ
      (.bound 3) (.bound 2) (.bound 1) .newest rfl hUV).mpr stat)
  obtain ⟨b,c,hb,hb',hc,ca,cb⟩ := target (lift n hnV) hn κ' γ' K' W' U' E' C' T'
    ((readγ γ).mpr rfl) kTruth wTruth powTruth interTruth badTruth statTruth
  have hbV := (v_transitive_l I rank) W hWV b.val hb'.1.1
  have hcV := (v_transitive_l I rank) W hWV c.val hc.1.1
  have trace : ∀ x, M.mem x E ↔ M.mem x K ∧ Wd_budget_d A t n x := by
    intro x
    refine (hE x).trans (and_congr_right fun hx => ?_)
    have hxX := tx K (ZF.v_mem_l I hZF hK hX hκ) x hx
    exact ((bh_tag_read_l hZF other hG hzt).trans
      ((row x).trans ⟨And.right,fun hD => ⟨hxX,hD⟩⟩)).symm
  have trace' := bh_tag_trace_l hZF hω tx tn h.embedding jt jn ik ie trace
  exact ⟨b.val,c.val,(read hbV).mp hb,(trace' b.val).mpr ⟨coverK b.val hbV,hb⟩,
    (ct_cond_native_l hZF tn ny targetZF lim rank h.cover wy W' b hω hωV hbV).mp hb',
    (ct_cond_native_l hZF tn ny targetZF lim rank h.cover wy W' c hω hωV hcV).mp hc,
    (ct_le_native_l hZF tn ny targetZF c C').mp ca,(ct_le_native_l hZF tn ny targetZF c b).mp cb⟩

end YesMetaZFC.SetTheory.Stationary
