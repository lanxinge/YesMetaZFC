import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinBudget

/-! # Woodin 谓词中的集合族截迹

用同一标签编码每个索引处的集合成员。截迹属于源模型时，它的初等像
在目标中仍由对应行与目标截迹的交给出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

-- 标签 t 的第 n 截面编码任务图在 n 处的值，即使该值本身不在 Vδ 中。
theorem wd_rows_exists_l (hZF : M.Models ZF) {δ X t F : M.Domain}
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
    obtain_dep ⟨hpX,r,i,c,D,hpr,hic,edge,hc⟩ := (read p).mp hp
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

noncomputable def wd_pure_m {n} (φ : Formula 1 n) : Formula 1 n :=
  spred_core_l (source_core_l φ)

theorem wd_pure_closed_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) :
    (wd_pure_m φ).FreeClosed := spred_core_closed_l _ (source_core_closed_l _ hφ)

theorem wd_pure_sat_l (hZF : M.Models ZF) {X A c R : M.Domain}
    (h : Spred_d (kp_pair_l (ZF.modelsKP hZF)) c X A R)
    (nn : Nonempty {x // M.mem x X}) {n} (φ : Formula 1 n)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) h.1.2.1) n) :
    Formula.satisfies ρ (wd_pure_m φ) ↔ Formula.satisfies
      (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l X nn) n) φ :=
  let η : Env (rt_model_l X nn) n := ⟨ρ.bound, ρ.free⟩
  (spred_core_sat_l _ (ZF.modelsKP hZF) h nn _ η).trans (source_core_sat_l φ η)

/-- 第二标签定义的交迹沿谓词嵌入运输到所有目标坐标。 -/
theorem wd_row_image_l (hZF : M.Models ZF) {ω X A N B i t n K K' E E' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hN : M.TransitiveSet N)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP hZF)) ω X A N B i)
    (it : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) t t i)
    (in₀ : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) n n i)
    (ik : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) K K' i)
    (ie : M.PairMember (kp_pair_l (ZF.modelsKP hZF)) E E' i)
    (trace : ∀ x, M.mem x E ↔ M.mem x K ∧ Wd_budget_d A t n x) :
    ∀ y, M.mem y E' ↔ M.mem y K' ∧ Wd_budget_d B t n y := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain_dep ⟨_,_,_,_,hx,hy,j⟩ := emb
  let nx : Nonempty {x // M.mem x X} := ⟨⟨t,j.1.1.input_mem_of_pairMember it⟩⟩
  let ny : Nonempty {x // M.mem x N} := ⟨⟨t,j.1.1.output_mem_of_pairMember it⟩⟩
  let φ : Formula 1 4 := .forallE (.iff (wd_pure_m (.mem .newest (.bound 1)))
    (.conj (wd_pure_m (.mem .newest (.bound 2))) (wd_budget_m (.bound 4) (.bound 3) .newest)))
  have closed : φ.FreeClosed := ⟨wd_pure_closed_l _ ⟨rfl,rfl⟩,wd_pure_closed_l _ ⟨rfl,rfl⟩,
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
    wd_budget_sat_l hZF hX hx, wd_budget_sat_l hZF hN hy, wd_pure_sat_l hZF hx nx, wd_pure_sat_l hZF hy ny,
    Formula.satisfies_mem_iff] at tr
  have target := tr.mp (fun x => trace x.val)
  intro y
  constructor
  · intro hy
    exact (target ⟨y,hN E' (j.1.1.output_mem_of_pairMember ie) y hy⟩).mp hy
  · rintro ⟨hK,hB⟩
    exact (target ⟨y,hN K' (j.1.1.output_mem_of_pairMember ik) y hK⟩).mpr ⟨hK,hB⟩

theorem wd_row_read_l (hZF : M.Models ZF) {A F X z t n b : M.Domain}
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

end YesMetaZFC.SetTheory.LargeCardinal
