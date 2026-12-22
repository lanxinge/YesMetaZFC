import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation

/-! # 带谓词 Jensen 弱凝聚的 Σ₁ 形式

先回拉 rudimentary 运算的存在见证，再对每个元素回拉一份有限生成证书。
收集源载体中可见的层索引，即可用宏后继之并的方程识别整个载体。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option backward.isDefEq.respectTransparency false in
theoremₛ pr_exists_base_l (h : M.Models KP) {c X A R}
    (hs : Spred_d I c X A R) (hx : M.TransitiveSet X) {n}
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) n) (φ : Delta0UnarySchema n) :
    Formula.satisfies ρ (.existsE (pr_base_m φ.code.erase)) ↔
      ∃ y, M.mem y X ∧ φ.toUnarySchema.denote (pr_env_l I (hs := hs) ρ) y := by
  rw [Formula.satisfies_exists_iff]
  have read (y : {z // M.mem z X}) : Formula.satisfies (ρ.push y) (pr_base_m φ.code.erase) ↔
      φ.toUnarySchema.denote (pr_env_l I (hs := hs) ρ) y.val := by
    have env : pr_env_l I (hs := hs) (ρ.push y) = (pr_env_l I (hs := hs) ρ).push y.val := by
      rw [Env.mk.injEq]
      exact ⟨by rowₛ, rfl⟩
    rw [pr_base_sat_l I h hs hx _ _ φ.delta0, env, UnarySchema.denote_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, (read y).mp hy⟩,
    fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, (read ⟨y, hy⟩).mpr he⟩⟩

set_option backward.isDefEq.respectTransparency false in
theoremₛ pr_exists_cut_l (h) ..
    (hs hx)
    (ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1) :
    Formula.satisfies ρ (.existsE (pr_cut_m (.bound 1) .newest)) ↔
      ∃ y, M.mem y X ∧ Ra_cut_d A (ρ.bound 0).val y := by
  simp only [Formula.satisfies_exists_iff, pr_cut_term_sat_l I h hs hx, Definitional.Term.eval_newest]
  change (∃ y : {z // M.mem z X}, Ra_cut_d A (ρ.bound 0).val y.val) ↔ _
  exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩⟩

theoremₛ spred_s1_rud_closed_l (h) {X A Y B j}
    (ed : Spred_s1_emb_d I X A Y B j) (hx) (hy : M.TransitiveSet Y)
    (hB : Ra_closed_d B Y) : Ra_closed_d A X := by
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  let fn := hj.inject.1
  constructor
  · intro k a b c ha hb hc y hky
    chaseₛ [fn] at a as ⟨a', ha', ea⟩
    chaseₛ [fn] at b as ⟨b', hb', eb⟩
    chaseₛ [fn] at c as ⟨c', hc', ec⟩
    let ρ := envₛ[(smdl_structure_l I (R := R) hs.1.2.1) | a, b, c]
    let η := envₛ[(smdl_structure_l I (R := S) ht.1.2.1) | a', b', c']
    let φ := jc_rud_s k
    have read (r : Env M 3) t : φ.toUnarySchema.denote r t ↔ Rd_fun_d k (r.bound 0) (r.bound 1) (r.bound 2) t := by
      simp only [schema_read, φ, jc_rud_s, rd_graph_sat_l h]; rfl
    obtain_dep ⟨v, hvY, hkv⟩ := hB.1.exists_l h k ha' hb' hc'
    have tr := hj.source (.existsE (pr_base_m φ.code.erase)) (pr_base_closed_l _ φ.code.closed)
      (.existsE (.bounded (.pure φ.delta0))) ρ η (by rowₛ)
    have target := (pr_exists_base_l I h ht hy η φ).mpr ⟨v, hvY, by balance [Iff.mpr, read, pr_env_l]⟩
    obtain_dep ⟨w, hwX, hkw⟩ := (pr_exists_base_l I h hs hx ρ φ).mp (tr.mpr target)
    exact rd_fun_unique_l h.1 ((read (pr_env_l I (hs := hs) ρ) w).mp hkw) hky ▸ hwX
  · intro x hx' v hv
    chaseₛ [fn] at x as ⟨u, hu, ex⟩
    let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1 := ⟨fun _ => ⟨x, hx'⟩, fun _ => ⟨x, hx'⟩⟩
    let η : Env (smdl_structure_l I (R := S) ht.1.2.1) 1 := ⟨fun _ => ⟨u, hu⟩, fun _ => ⟨u, hu⟩⟩
    obtainₛ w from ra_cut_exists_l h B u
    let p := class! ⟪x | ∃ y, ⌜pr_cut_m⌝ₚ(x, y)⟫
    have cl : p.FreeClosed := pr_cut_closed_l (.bound 1 : Term 2) .newest rfl rfl
    have tr := hj.source p cl (.existsE (.bounded (.cut _ _))) ρ η (fun _ => ex)
    obtain_dep ⟨z, hz, hcut⟩ := (pr_exists_cut_l I h hs hx ρ).mp
      (tr.mpr ((pr_exists_cut_l I h ht hy η).mpr ⟨w, hB.2 u hu w hw, hw⟩))
    exact ra_cut_unique_l h.1 hcut hv ▸ hz

/-- 可见宏层的后继覆盖载体时，载体恰为可见索引序数对应的层。 -/
theoremₛ ra_covered_level_l (Z : M.Models ZF) {A C} (hc : M.TransitiveSet C) (closed : Ra_closed_d A C)
    (cover : ∀ t, M.mem t C → Ra_covered_d A C t) : Ra_level_d A C := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a, oa, seen⟩ := ra_indices_l Z hc closed.1
  obtain ⟨Y, hy⟩ := ja_value_exists_l K A a
  have e : C = Y := by
    apply h.1.eq_of_same_members; intro t
    rw [ja_value_equation_l K hy t]
    constructor
    · intro ht
      obtain_dep ⟨i, X, V, oi, hXC, hx, hv, htV⟩ := cover t ht
      exact ⟨i, (seen i).mpr ⟨oi, X, hXC, hx⟩, X, hx, V, hv, htV⟩
    · rintro ⟨i, hi, X, hx, V, hv, htV⟩
      obtain_dep ⟨_, X', hXC, hx'⟩ := (seen i).mp hi
      have same := ja_value_unique_l K hx' hx
      have hX : M.mem X C := same ▸ hXC
      exact ja_step_le_l K (hc X hX) hX closed hv t htV
  exact ⟨a, oa, e.symm ▸ hy⟩

/-- Jensen 弱凝聚，初等性只用于带谓词语言的 Σ₁ 公式。 -/
theoremₛ spred_sigma1_condensation_l (Z) {ω A B C D a j}
    (hw : M.IsOmega ω) (hc) (oa : M.IsOrdinal a)
    (hd : Ja_value_d B a D) (ed : Spred_s1_emb_d I C A D B j) : Ra_level_d A C := by
  let K := ZF.models_kpi_l Z
  have td := ja_value_trans_l K hd
  have cd := ja_value_closed_l K oa hd
  haveₛ cc := spred_s1_rud_closed_l via [ZF.modelsKP Z]
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  apply ra_covered_level_l Z hc cc
  intro x hx
  chaseₛ [hj.inject] at x as ⟨y, hy, hxy⟩
  let ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
  let η : Env (smdl_structure_l I (R := S) ht.1.2.1) 1 := ⟨fun _ => ⟨y, hy⟩, fun _ => ⟨y, hy⟩⟩
  have eq := hj.source pr_generation_m pr_generation_closed_l pr_generation_sigma1_l ρ η (fun _ => hxy)
  balance [pr_generation_sound_l, eq.mpr, pr_generation_total_l]

/-- 共尾像中的每个常值界都由一份有界生成证书覆盖。 -/
theoremₛ spred_cofinal_level_l (Z) {ω A B X Y a j}
    (hw oa) (hx : Ja_value_d A a X)
    (ty : M.TransitiveSet Y) (cy : Ra_closed_d B Y) (emb : Spred_s1_emb_d I X A Y B j)
    (cof : ∀ y, M.mem y Y → ∃ U V, M.PairMember I U V j ∧ M.mem y V) : Ra_level_d B Y := by
  obtain_dep ⟨c, R, d, S, sx, sy, hj⟩ := emb
  apply ra_covered_level_l Z ty cy
  intro y hy
  obtain_dep ⟨U, V, huv, hyV⟩ := cof y hy
  chaseₛ as hU : M.mem U X
  chaseₛ as hV : M.mem V Y
  obtain ⟨ρ, hρ, cert⟩ := fillₛ pr_generation_pool_total_l via []
  have ex i := hj.inject.1.2.2 (ρ.bound i).val (ρ.bound i).property
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 8 :=
    ⟨fun i => ⟨Classical.choose (ex i), (Classical.choose_spec (ex i)).1⟩, fun _ => ⟨V, hV⟩⟩
  have graph i : M.PairMember I (ρ.bound i).val (η.bound i).val j := (Classical.choose_spec (ex i)).2
  have eq : (η.bound 7).val = V := hj.inject.1.1.2 _ _ _ (graph 7) (hρ.symm ▸ huv)
  exact pr_generation_pool_sound_l I Z hw sy ty η
    ((fillₛ hj.source .. pr_generation_pool_closed_l (.bounded pr_generation_pool_delta_l) ρ η graph).mp cert)
    (eq.symm ▸ hyV)

theoremₛ pr_level_at_sigma1_l {n} (a U : Term n) : Pr_sigma1_d (pr_level_at_m a U) :=
  .existsE (.existsE (.bounded (.conj (.cut _ _) (.pure (ra_history_delta_l ..)))))

/-- 层索引在图的定义域中时，有界初等性已足以搬运真实的宏层历史。 -/
theoremₛ Spred_s0map_d.level_l (Z) {c d X Y A B R S j a b U V}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S) (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty) (cl : Ra_closed_d A X)
    (ab : M.PairMember I a b j) (uv : M.PairMember I U V j) (oa)
    (hU : Ja_value_d A a U) : M.IsOrdinal b ∧ Ja_value_d B b V := by
  let i : {x // M.mem x X} := ⟨a,by chaseₛ⟩
  let i' : {x // M.mem x Y} := ⟨b,by chaseₛ⟩
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 :=
    envₛ[⟨U,f.inject.1.input_mem_of_pairMember uv⟩, i]
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 :=
    envₛ[⟨V,f.inject.1.output_mem_of_pairMember uv⟩, i']
  have sat := (pr_level_at_sat_l I Z sx tx cl ρ (.bound 1) .newest).mpr ⟨oa,hU⟩
  exact pr_level_at_sound_l I Z sy ty η (.bound 1) .newest
    (f.sigma1_forward_l I (pr_level_at_sigma1_l ..) (pr_level_at_closed_l _ _ rfl rfl) ρ η (by rowₛ) sat)

/-- 原层和坍塌层的宏观索引可比较，逆坍塌把每个可见层的索引送到原层索引以下。 -/
theoremₛ spred_sigma1_height_l (Z) {A B C D b a j}
    (ob : M.IsOrdinal b) (oa) (hc : Ja_value_d A b C) (hd ed) : M.MemberSubset b a := by
  let h := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tc := ja_value_trans_l K hc
  have td := ja_value_trans_l K hd
  have cc := ja_value_closed_l K ob hc
  have cd := ja_value_closed_l K oa hd
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := ed
  let src (x : {x // M.mem x C}) (y : {x // M.mem x C}) := envₛ[(smdl_structure_l I (R := R) hs.1.2.1) | y, x]
  let dst (x : {x // M.mem x D}) (y : {x // M.mem x D}) := envₛ[(smdl_structure_l I (R := S) ht.1.2.1) | y, x]
  have indices i (hi : M.mem i b) k (ik : M.PairMember I i k j) : M.mem k a := by
    obtain ⟨U, hu⟩ := ja_value_exists_l K A i
    haveₛ ui := ja_value_mem_l via []
    chaseₛ [hj.inject] at U as ⟨V, hv, uv⟩
    let ρ := src ⟨i, ja_value_ordinals_l K ob hc i hi⟩ ⟨U, ui⟩
    let η := dst ⟨k, by chaseₛ⟩ ⟨V, hv⟩
    let p := set! (x y) ⟪⌜pr_level_at_m⌝ₚ(y, x)⟫
    have tr := hj.source p (pr_level_at_closed_l (.bound 1 : Term 2) .newest rfl rfl)
      (pr_level_at_sigma1_l _ _) ρ η (by rowₛ)
    have hk := (pr_level_at_sat_l I Z ht td cd η (.bound 1) .newest).mp
      (tr.mp ((pr_level_at_sat_l I Z hs tc cc ρ (.bound 1) .newest).mpr ⟨ob.mem hi, hu⟩))
    balance [ra_level_lt_l, hk.1, hk.2]
  have strict i k x y (ix : M.PairMember I i x j) (ky : M.PairMember I k y j) (hik : M.mem i k) : M.mem x y := by
    let ρ := src ⟨i, by chaseₛ⟩ ⟨k, by chaseₛ⟩
    let η := dst ⟨x, by chaseₛ⟩ ⟨y, by chaseₛ⟩
    let p := set! (x y) ⟪⌜pr_mem_m⌝ₚ(y, x)⟫
    have tr := hj.source p (pr_mem_closed_l (.bound 1 : Term 2) .newest rfl rfl)
      (.bounded (.member _ _)) ρ η (by rowₛ)
    balance [Iff.mp, pr_mem_sat_l, (tr.mp ((pr_mem_sat_l I h hs ρ (.bound 1) .newest).mpr hik))]
  let ρ := envₛ[j, b]
  let φ : UnarySchema 2 := { code := closedₛ set! (x R z) ⟪x ∈ z → ∀ y, ⟨x, y⟩[𝒞] ∈ R → x ⊆ y⟫ }
  have sat i : φ.denote ρ i ↔ (M.mem i b → ∀ k, M.PairMember I i k j → M.MemberSubset i k) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_subset_iff]; rfl
  have all := (KPi.models_iff_l.mp K).2 φ ρ (by
    intro i ih
    apply (sat i).mpr
    intro hi k ik t ht'
    have ti := ob.transitive i hi t ht'
    chaseₛ [hj.inject, (ja_value_ordinals_l K ob hc t ti)] at t as ⟨x, _, tx⟩
    haveₛ hx := strict via []
    rcases KP.ordinal_trichotomy_l h (ob.mem ti) (oa.mem (indices t ti x tx)) with rfl | htX | hxT
    · exact hx
    · exact (oa.mem (indices i hi k ik)).transitive x hx t htX
    · exact (KP.mem_irrefl_d h x ((sat t).mp (ih t ht') ti x tx x hxT)).elim)
  intro i hi
  chaseₛ [hj.inject, (ja_value_ordinals_l K ob hc i hi)] at i as ⟨k, _, ik⟩
  have hk := indices i hi k ik
  rcases KP.ordinal_trichotomy_l h (ob.mem hi) (oa.mem hk) with rfl | hiK | hkI
  · exact hk
  · balance [oa.transitive]
  · exact (KP.mem_irrefl_d h k ((sat i).mp (all i) hi k ik k hkI)).elim

/-- 直接从集合编码的 Σ₁ 初等子结构构造其 Jensen 层坍塌。 -/
theoremₛ ra_sigma1_hull_collapse_l (Z) {ω c d U A R X S a}
    (hw oa) (hu : Ja_value_d A a U)
    (hm : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A R)
    (hs : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U R X S)
    (he : Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) hs) :
    let J := kp_pair_l (ZF.modelsKP Z)
    ∃ B D F j b, M.IsOrdinal b ∧ Ja_value_d D b B ∧ M.MemberSubset b a ∧
      Mc_iso_d X B F ∧ Spred_s1_emb_d J B D U A j ∧
      M.IsSetBijectionFromTo J j B X ∧ (∀ x y, M.PairMember J y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨B, D, F, j, hb, hf, hE, bij, inv, pred⟩ :=
    spred_s1sub_collapse_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) hu) hm hs he
  obtain_dep ⟨b, ob, hB⟩ := spred_sigma1_condensation_l J Z hw hb oa hu hE
  exact ⟨B, D, F, j, b, ob, hB, by balance [spred_sigma1_height_l] , hf, hE, bij, inv, pred⟩

end YesMetaZFC.SetTheory.InnerModel
