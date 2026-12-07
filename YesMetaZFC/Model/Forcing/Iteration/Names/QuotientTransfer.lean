import YesMetaZFC.Model.Forcing.Iteration.Names.ProjectionName
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic
import YesMetaZFC.Model.Forcing.Iteration.Names.QuotientOrder
import YesMetaZFC.Model.Forcing.Iteration.Names.Bounded

section _merged_0_QuotientEntry
/-! # 前缀被接受后进入新阶段商偏序

真实限制函数确定旧条件的前缀。该函数值被当前泛型接受，恰好使原条件进入
当前商条件名称；规范 N 成员力迫保证仍使用同一个内部小模型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

/-- 投影名称被当前泛型接受时，原名称进入该阶段的实际 N 商条件集。 -/
theorem row_quot_enter_l (hZF : M.Models ZF) {β B R b D N f F c ν γ K τ σ p}
    (O : Cond_order_d M B R B) (hb : M.mem b B) (hp : Below_d M B R B p b)
    (hf : Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D B f)
    (hF : Check_d M b f F) (hc : Check_d M b D c) (hν : Check_d M b N ν)
    (hγ : Gname_d (M := M) B b γ)
    (hK : Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β B b D N K)
    (hτ : Name_d M B τ) (hσ : Name_d M B σ)
    (hτc : Mem_force_d M B R B p τ c) (hτν : Mem_force_d M B R B p τ ν)
    (hτσ : Rel_force_d M B R B F p τ σ) (hσγ : Mem_force_d M B R B p σ γ) :
    Mem_force_d M B R B p τ K := by
  let ρ₀ : Env M 5 := ((((⟨fun _ => β, fun _ => β⟩ : Env M 1).push B).push R).push b).push D
  let ρ₁ : Env M 10 := ((((ρ₀.push N).push f).push F).push c).push ν
  let ρ : Env M 15 := ((((ρ₁.push γ).push K).push τ).push σ).push p
  let φ : Formula 1 2 := .mem (.bound 0) (.bound 1)
  let es : Fin 2 → Term 15 := Fin.cases (.bound 2) (fun _ => .bound 3)
  let ψ : Formula 1 15 := .conj (.mem (.bound 11) (.bound 13))
    (.conj (below_m (.bound 13) (.bound 12) (.bound 13) (.bound 0) (.bound 11))
    (.conj (row_proj_m (.bound 14) (.bound 10) (.bound 13) (.bound 8))
    (.conj (check_m (.bound 11) (.bound 8) (.bound 7))
    (.conj (check_m (.bound 11) (.bound 10) (.bound 6))
    (.conj (check_m (.bound 11) (.bound 9) (.bound 5))
    (.conj (gname_m (.bound 13) (.bound 11) (.bound 4))
    (.conj (row_quot_m (.bound 14) (.bound 13) (.bound 11) (.bound 10) (.bound 9) (.bound 3))
    (.conj (name_m (.bound 13) (.bound 1))
    (.conj (mem_force_m (.bound 13) (.bound 12) (.bound 13) (.bound 0) (.bound 2) (.bound 6))
    (.conj (mem_force_m (.bound 13) (.bound 12) (.bound 13) (.bound 0) (.bound 2) (.bound 5))
    (.conj (rel_force_m (.bound 13) (.bound 12) (.bound 13) (.bound 7) (.bound 0) (.bound 2) (.bound 1))
      (mem_force_m (.bound 13) (.bound 12) (.bound 13) (.bound 0) (.bound 1) (.bound 4)))))))))))))
  have hφ : φ.FreeClosed := by simp only [φ, Definitional.Formula.FreeClosed]; exact ⟨rfl, rfl⟩
  have hψ : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed]
  have raw (A : SetTheory.Structure.{u}) (hA : A.Models ZF) (η : Env A 15) : Formula.satisfies η ψ ↔
      A.mem (η.bound 11) (η.bound 13) ∧ Below_d A (η.bound 13) (η.bound 12) (η.bound 13) (η.bound 0) (η.bound 11) ∧
      Row_proj_d (kpair_interpretation_l A hA.1 (KP.exists_pair (ZF.modelsKP hA))) (η.bound 14) (η.bound 10) (η.bound 13) (η.bound 8) ∧
      Check_d A (η.bound 11) (η.bound 8) (η.bound 7) ∧ Check_d A (η.bound 11) (η.bound 10) (η.bound 6) ∧
      Check_d A (η.bound 11) (η.bound 9) (η.bound 5) ∧ Gname_d (M := A) (η.bound 13) (η.bound 11) (η.bound 4) ∧
      Row_quot_d (kpair_interpretation_l A hA.1 (KP.exists_pair (ZF.modelsKP hA))) (η.bound 14) (η.bound 13) (η.bound 11)
        (η.bound 10) (η.bound 9) (η.bound 3) ∧ Name_d A (η.bound 13) (η.bound 1) ∧
      Mem_force_d A (η.bound 13) (η.bound 12) (η.bound 13) (η.bound 0) (η.bound 2) (η.bound 6) ∧
      Mem_force_d A (η.bound 13) (η.bound 12) (η.bound 13) (η.bound 0) (η.bound 2) (η.bound 5) ∧
      Rel_force_d A (η.bound 13) (η.bound 12) (η.bound 13) (η.bound 7) (η.bound 0) (η.bound 2) (η.bound 1) ∧
      Mem_force_d A (η.bound 13) (η.bound 12) (η.bound 13) (η.bound 0) (η.bound 1) (η.bound 4) := by
    let J := kpair_interpretation_l A hA.1 (KP.exists_pair (ZF.modelsKP hA))
    simp only [ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, below_sat_l A hA.1,
      row_proj_sat_l J hA.1, check_sat_l A hA.1, gname_sat_l hA.1, row_quot_sat_l J hA.1,
      name_sat_l A hA.1, mem_force_sat_l A hA.1, rel_force_sat_l A hA.1]
    rfl
  have hf' := forces_of_generics_l φ hφ ψ hψ es (.bound 13) (.bound 12) (.bound 13) (.bound 0)
    (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
    (fun A hA η O' _ _ _ hh U hU hpU ξ hξ => ?_) hZF ρ O (Fin.cases hτ (fun _ => hK.1)) hp.1 hp.2.1
      ((raw M hZF ρ).mpr ⟨hb, hp, hf, hF, hc, hν, hγ, hK, hσ, hτc, hτν, hτσ, hσγ⟩)
  · exact (forces_mem_l hZF.1 (.bound 0) (.bound 1) ⟨fun i => (es i).eval ρ, ρ.free⟩ p).mp hf'
  · obtain_dep ⟨hb', hp', hf', hF', hc', hν', hγ', hK', hσ', hτc', hτν', hτσ', hσγ'⟩ := (raw A hA η).mp hh
    let E := extension_l A hA (η.bound 13) (η.bound 12) (η.bound 13) U
    have hbU := hU.upward _ _ hpU hb' hp'.2.2
    obtain_dep ⟨e, hv, hm, hi⟩ := check_map_l O' hA hU hbU
    obtain_dep ⟨y, hy⟩ := name_value_l (R := η.bound 12) (z := η.bound 13) (U := U) hσ'
    obtain_dep ⟨G, hG⟩ := name_value_l (R := η.bound 12) (z := η.bound 13) (U := U) hγ'.1
    have hxD := (qval_mem_forcing_l O' hA hU (hξ 0) (hv _ _ hc')).mp ⟨η.bound 0, hpU, hτc'⟩
    obtain_dep ⟨r, hr, hrx⟩ := (hm (η.bound 10) (ξ.bound 0)).mp hxD
    have hxN := (qval_mem_forcing_l O' hA hU (hξ 0) (hv _ _ hν')).mp ⟨η.bound 0, hpU, hτν'⟩
    have hrN := (image_member_l e hi hm).mp (hrx.symm ▸ hxN)
    have hry := (rel_force_truth_l O' hA hU (hξ 0) hy (hv _ _ hF')).mp ⟨η.bound 0, hpU, hτσ'⟩
    obtain_dep ⟨a, _, hra⟩ := hf'.1.2.2 r hr
    have hEN := extension_ext_l O' hA hU
    have hFunc := image_function_l (hEN := hEN) (hPN := internal_pair_l O' hA hU) e hi hm hf'.1
    have hea := (image_entry_iff_l e hi hm (KP.exists_pair (ZF.modelsKP hA)) hEN r a (η.bound 8)).mp hra
    have hya : y = e a := hFunc.1.2 (e r) y (e a) (hrx.symm ▸ hry) hea
    have hyG := (qval_mem_forcing_l O' hA hU hy hG).mp ⟨η.bound 0, hpU, hσγ'⟩
    obtain_dep ⟨a', haU, hae⟩ := (gname_value_l hA O' hU hγ' hG e hv y).mp hyG
    have haa := hi (hae.trans hya)
    apply (Formula.satisfies_mem_iff ξ (.bound 0) (.bound 1)).mpr
    exact (row_quot_value_l hA O' hU hK' (hξ 1) e hv (ξ.bound 0)).mpr
      ⟨r, a, hr, hrN, ((hf'.2 r a).mp hra).2, haa ▸ haU, hrx⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_QuotientEntry

section _merged_1_QuotientTransfer
/-! # 变动前缀时的商成员与实际尾部比较

前缀名称被下一阶段接受后，原名称自动进入新的商条件集。两段实际尾部加强
通过规范拼接的结合律复合，保留适用于非分离预序的字面序比较。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

/-- 前段名称原样搬到新阶段；投影被接受即自动得到新的商成员力迫。 -/
theorem row_quot_transfer_l (hZF : M.Models ZF) {α B R b β E T D N τ σ p q K γ f F}
    (h : Row_stage_d M α B R b) (L : Cond_order_d M E T E)
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R E T)
    (hq : M.mem q E)
    (hpq : M.IsRestrictionOf (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p q α)
    (hf : Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D E f)
    (hF : Check_d M b f F)
    (hK : Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B b D N K)
    (hτ : Name_d M B τ) (hσ : Name_d M B σ) (hτK : Mem_force_d M B R B p τ K)
    (hτσ : Rel_force_d M B R B F p τ σ) (hγ : Gname_d (M := M) E b γ) (hσγ : Mem_force_d M E T E q σ γ) :
    ∃ K', Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β E b D N K' ∧
      Name_d M E τ ∧ Mem_force_d M E T E q τ K' := by
  have hp := hτK.1
  have hb := k.mem b h.base
  have hqp : Below_d M E T E q p := ⟨hq, (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) E (he ▸ hq)), k.below q p hq hpq⟩
  have hqb : Below_d M E T E q b := ⟨hq, hqp.2.1,
    L.trans q p b hq (k.mem p hp) hb hqp.2.2 ((k.order p b hp h.base).mpr (h.top p hp))⟩
  obtain_dep ⟨c, hc, hcn, _⟩ := zf_check_l M hZF h.base D
  obtain_dep ⟨ν, hν, hνn, _⟩ := zf_check_l M hZF h.base N
  have mem {X v} (hv : Check_d M b X v) (hvn : Name_d M B v)
      (hX : ∀ r, M.mem r D → M.mem r N → M.mem r X) : Mem_force_d M E T E q τ v :=
    (regular_mem_l L τ v).1 p q (k.mem p hp) hqp ((row_mem_force_l hZF h.order L k hp hτ hvn).mp
      (row_quot_subset_l hZF h.order h.base hK hX hv (h.top p hp) hτK))
  have hFn := check_name_l M (check_range_l M hZF) h.base hF
  have hrel := (rel_force_regular_l L hZF (row_name_l k hFn) (row_name_l k hτ) (row_name_l k hσ)).1 p q (k.mem p hp) hqp
    ((row_rel_force_l hZF h.order L k hp hFn hτ hσ).mp hτσ)
  obtain_dep ⟨K', hK'⟩ := row_quot_exists_l hZF hb β D N
  exact ⟨K', hK', row_name_l k hτ, row_quot_enter_l hZF L hb hqb hf hF hc hν hγ hK'
    (row_name_l k hτ) (row_name_l k hσ) (mem hc hcn (fun _ hr _ => hr))
      (mem hν hνn (fun _ _ hrN => hrN)) hrel hσγ⟩

/-- 两段真实尾部加强复合；证明使用前缀投影的决定分支和拼接结合律。 -/
theorem row_quot_lower_comp_l (hZF : M.Models ZF) {ω χ H c J d N S α B R b β E T D V τ σ p q r f}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ)
    (hH : H_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) χ H)
    (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) x y J ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) c d H J N S)
    (hElem : Selem_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω c d)
    (hβN : M.mem β N) (hαβ : M.MemberSubset α β) (h : Row_stage_d M α B R b)
    (L : Cond_order_d M E T E)
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R E T)
    (hf : Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D E f)
    (hApp : Check_app_d M B R B b f τ σ) (hτ : Name_d M B τ) (hq : M.mem q E)
    (hpq : M.IsRestrictionOf (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) p q α)
    (hqr : M.IsRestrictionOf (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) q r β)
    (h₀ : Row_quot_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R b E T N σ p q)
    (h₁ : Row_quot_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β E T b D V N τ q r) :
    Row_quot_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R b D V N τ p r := by
  intro u a v c hc hcp w hw
  obtain_dep ⟨hu, huN, ha, hau, huv, hca, heq⟩ := hc
  obtain_dep ⟨x, hx, hux⟩ := hf.1.2.2 u hu
  have hxu := ((hf.2 u x).mp hux).2
  have hxN := selem_restriction_l hZF hω hχ hH hJ hSub hElem hβN huN hxu
  obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF h.base x
  have hσt := hApp c u x v t ⟨hcp.1, hcp.2.1, h.top c hcp.1⟩ hux huv ht heq
  obtain_dep ⟨q', hq'⟩ := row_splice_exists_l M hZF α c q
  obtain_dep ⟨hq'E, hq'q, hq'c⟩ := k.splice q p c q' hq hpq hcp.1 hcp.2.2 hq'
  have hq'x := h₀ x a t c ⟨hx, hxN, ha, hxu.trans hau hαβ, ht, hca, hσt⟩ hcp q' hq'
  have hvn := check_name_l M (check_range_l M hZF) h.base huv
  have heq' := (row_eq_force_l hZF h.order L k hcp.1 hτ hvn).mp heq
  have hn : q' ≠ E := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) E (he ▸ hq'E)
  have heq'' := eq_force_lower_l L hZF (row_name_l k hτ) (row_name_l k hvn) c q' (k.mem c hcp.1)
    ⟨hq'E, hn, hq'c⟩ heq'
  exact h₁ u x v q' ⟨hu, huN, hx, hxu, huv, ⟨hq'E, hn, hq'x⟩, heq''⟩
    ⟨hq'E, hn, hq'q⟩ w (row_splice_nested_l hZF.1 hαβ hqr.2 hq' hw)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientTransfer
