import YesMetaZFC.SetTheory.InnerModel.Order.Sigma1
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

section _merged_0_Local
/-! # 参数与关系表的局部封闭性

传递界在原闭包内逐个构造并有限合并；随后对实际关系公式进行有界分离。
输出关系也有闭包内传递界，因此可以继续充当下一步规范扩张的参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rw_rel_enclosed_l (hKP : M.Models KP) {C : M.Domain} (hC : Rd_closed_d C) (hc : M.TransitiveSet C)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (hρ : ∀ i, ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem (ρ.bound i) T)
    {X S : M.Domain} (hX : ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem X T)
    (hs : Rw_rel_d (φ.toBinarySchema.denote ρ) X S) :
    ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem S T := by
  obtain_dep ⟨A, hAC, ha, hXA⟩ := hX
  have hXC := hc A hAC X hXA
  obtain_dep ⟨P, hPC, hp⟩ := hC.exists_l hKP .prod hXC hXC hXC
  obtain_dep ⟨B, hBC, hb, hPB⟩ := rd_relation_enclosed_l hKP hC hAC ha hPC (by
    intro p hpP
    obtain_dep ⟨x, y, hx, hy, he⟩ := (hp p).mp hpP
    exact ⟨x, y, ha X hXA x hx, ha X hXA y hy, he⟩)
  let η := ρ.push X
  obtain_dep ⟨T, hTC, ht, bt, hη⟩ := rd_finite_enclosed_l hKP hC hBC hb (List.ofFn η.bound) (by
    intro a hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    exact Fin.cases ⟨A, hAC, ha, hXA⟩ hρ i)
  obtain_dep ⟨Y, hYC, hy⟩ := rd_separation_l hKP hC hc hTC ht (rw_slice_s φ) η
    (fun i => hη _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) (bt P hPB)
  have hy' : Rw_rel_d (φ.toBinarySchema.denote ρ) X Y := by
    intro p
    rw [hy p]
    change (M.mem p P ∧ (rw_slice_s φ).toUnarySchema.denote (ρ.push X) p) ↔ _
    rw [rw_slice_sat_l hKP.1]
    exact ⟨And.right, fun h => ⟨h.elim (fun x hx => hx.2.elim
      (fun y hy => (hp p).mpr ⟨x, y, hx.1, hy.1, hy.2.1⟩)), h⟩⟩
  have he := hy'.unique_l hKP.1 hs
  subst Y
  obtain_dep ⟨V, hVC, hv, _, hSV⟩ := rd_bounded_enclosed_l hKP hC hTC ht hYC
    (fun p hpS => ht P (bt P hPB) p ((hy p).mp hpS).1)
  exact ⟨V, hVC, hv, hSV⟩

theorem rw_domain_closed_l (hKP : M.Models KP) {C U P : M.Domain} (hC : Rd_closed_d C)
    (hU : M.mem U C) (hp : Rw_domain_d U P) : M.mem P C := by
  obtain_dep ⟨A, hAC, ha⟩ := hC.exists_l hKP .prod hU hU hU
  obtain_dep ⟨B, hBC, hb⟩ := hC.exists_l hKP .prod hU hAC hU
  have he : B = P := by
    apply hKP.1.eq_of_same_members; intro p
    rw [hb p, hp p]
    constructor
    · rintro ⟨a, q, haU, hqA, hpq⟩
      obtain_dep ⟨b, c, hbU, hcU, hq⟩ := (ha q).mp hqA
      exact_pack ⟨a, haU, b, hbU, c, hcU, q, hq, hpq⟩
    · rintro ⟨a, haU, b, hbU, c, hcU, q, hq, hpq⟩
      exact ⟨a, q, haU, (ha q).mpr ⟨b, c, hbU, hcU, hq⟩, hpq⟩
  exact he ▸ hBC

theorem rw_image_enclosed_l (hKP : M.Models KP) {C U P Y : M.Domain} (hC : Rd_closed_d C)
    (hU : M.mem U C) (hu : M.TransitiveSet U) (k : Rd_sym) (hp : Rw_domain_d U P) (hy : Rw_image_d k U P Y) :
    ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem Y T := by
  obtain_dep ⟨A, hAC, ha⟩ := rd_family_image_l hKP hC hU hu k
  have values x : (∃ p, M.mem p P ∧ Rw_fun_d k U p x) ↔
      ∃ a b c, M.mem a U ∧ M.mem b U ∧ M.mem c U ∧ Rd_fun_d k a b c x := by
    constructor
    · rintro ⟨_, _, a, ha, b, hb, c, hc, _, h⟩; exact_pack ⟨a, b, c, ha, hb, hc, h⟩
    · rintro ⟨a, b, c, ha, hb, hc, h⟩
      obtain_dep ⟨q, hq⟩ := (kp_pair_l hKP).total b c
      obtain_dep ⟨p, hpq⟩ := (kp_pair_l hKP).total a q
      exact_pack ⟨p, (hp p).mpr ⟨a, ha, b, hb, c, hc, q, hq, hpq⟩, a, ha, b, hb, c, hc, ⟨q, hq, hpq⟩, h⟩
  have he : A = Y := hKP.1.eq_of_same_members _ _ fun x => (ha x).trans ((hy x).trans (values x)).symm
  subst A
  obtain_dep ⟨V, hv⟩ := rd_step_exists_l hKP U
  obtain_dep ⟨T, hTC, ht, _, hYT⟩ := rd_bounded_enclosed_l hKP hC (rd_step_closed_l hKP hC hU hu hv)
    (rd_step_transitive_l hKP.1 hu hv) hAC (by
      intro x hx
      obtain_dep ⟨a, b, c, ha, hb, hc, h⟩ := (values x).mp ((hy x).mp hx)
      exact (hv x).mpr (Or.inr ⟨k, a, b, c, ha, hb, hc, h⟩))
  exact ⟨T, hTC, ht, hYT⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Local

section _merged_1_LocalStep
/-! # 规范追加及其证书留在同一闭包

原输入的参数域固定；每次把像序及追加后的关系表重新界在闭包中的传递集合内。
有限菜单归纳同时保存实际构造证书，避免只证明输出在层内却遗失验证见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rw_add_local_l (hKP : M.Models KP) {C U R P V S W T : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hU : M.mem U C) (hu : M.TransitiveSet U) {k} (hp : Rw_domain_d U P)
    (hR : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem R A)
    (hV : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem V A)
    (hS : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem S A) (h : Rw_add_d k U R P V S W T) :
    ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ Rw_add_cert_d k B U R P V S W T ∧
      (∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem W A) ∧
      (∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem T A) := by
  obtain_dep ⟨Y, Q, hy, hq, hw, ht⟩ := h
  obtain_dep ⟨A, hAC, ha, _, hUA⟩ := rd_bounded_enclosed_l hKP hC hU hu hU (fun _ h => h)
  have hUe : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem U A := ⟨A, hAC, ha, hUA⟩
  have hP := rd_triples_enclosed_l hKP hC hU hu (rw_domain_closed_l hKP hC hU hp) (by
    intro p hpP; obtain_dep ⟨a, ha, b, hb, c, hc, ht⟩ := (hp p).mp hpP; exact_pack ⟨a, b, c, ha, hb, hc, ht⟩)
  have hY := rw_image_enclosed_l hKP hC hU hu k hp hy
  let ρ : Env M 3 := ⟨Fin.cases U (Fin.cases R (fun _ => P)), fun _ => U⟩
  have hQ := rw_rel_enclosed_l hKP hC hc (rw_cmp_s k) ρ
    (Fin.cases hUe (Fin.cases hR (fun _ => hP))) hY
    (hq.congr_l fun x y => (rw_cmp_sat_l hKP k ρ x y).symm)
  have hW := rd_union_enclosed_l hKP hC hc hV hY hw
  let η : Env M 3 := ⟨Fin.cases V (Fin.cases S (fun _ => Q)), fun _ => U⟩
  have hT := rw_rel_enclosed_l hKP hC hc rw_append_s η
    (Fin.cases hV (Fin.cases hS (fun _ => hQ))) hW
    (ht.congr_l fun x y => (rw_append_sat_l hKP.1 η x y).symm)
  obtain_dep ⟨B, hBC, hbT, _, hb⟩ := rd_finite_enclosed_l hKP hC hU hu [Y, Q] (by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hY
    · have he : x = Q := List.mem_singleton.mp hx; exact he ▸ hQ)
  exact_pack ⟨B, hBC, hbT, ⟨Y, hb Y (by simp), Q, hb Q (by simp), hy, hq, hw, ht⟩, hW, hT⟩

theorem rw_fold_local_l (hKP : M.Models KP) {C U R P V S W T : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hU : M.mem U C) (hu : M.TransitiveSet U) (L : List Rd_sym) (hp : Rw_domain_d U P)
    (hR : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem R A)
    (hV : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem V A)
    (hS : ∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem S A) (h : Rw_fold_d L U R P V S W T) :
    ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ Rw_fold_cert_d L B U R P V S W T ∧
      (∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem W A) ∧
      (∃ A, M.mem A C ∧ M.TransitiveSet A ∧ M.mem T A) := by
  induction L generalizing V S with
  | nil => exact_pack ⟨U, hU, hu, h, h.1.symm ▸ hV, h.2.symm ▸ hS⟩
  | cons k L ih =>
    obtain_dep ⟨A, Q, h, hf⟩ := h
    obtain_dep ⟨D, hDC, hdT, hd, hA, hQ⟩ := rw_add_local_l hKP hC hc hU hu hp hR hV hS h
    obtain_dep ⟨E, hEC, heT, he, hW, hT⟩ := ih hA hQ hf
    have hD := rd_transitive_enclosed_l hKP hC hDC hdT
    have hE := rd_transitive_enclosed_l hKP hC hEC heT
    obtain_dep ⟨B, hBC, hbT, _, hb⟩ := rd_finite_enclosed_l hKP hC hU hu [A, Q, D, E] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx.elim (fun h => h ▸ hA) (fun h => h.elim (fun h => h ▸ hQ)
        (fun h => h.elim (fun h => h ▸ hD) (fun h => h ▸ hE))))
    obtain_dep ⟨Y, hyD, Z, hzD, hd⟩ := hd
    exact_pack ⟨B, hBC, hbT, ⟨A, hb A (by simp), Q, hb Q (by simp),
      ⟨Y, hbT D (hb D (by simp)) Y hyD, Z, hbT D (hb D (by simp)) Z hzD, hd⟩,
      rw_fold_cert_mono_l he (hbT E (hb E (by simp)))⟩, hW, hT⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_LocalStep

section _merged_2_LocalSuccessor
/-! # 规范微后继的层内 Σ₁ 解释

同时把载体、序关系和整份 Δ₀ 证书放入同一个传递 rud 闭包。
最后用矩阵的绝对性识别层内解释；层本身不需要满足 KP。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem rw_adjoin_local_l (hKP : M.Models KP) {C U R A Q : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hU : M.mem U C) (hu : M.TransitiveSet U)
    (hR : ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem R T) (h : Rw_adjoin_d U R A Q) :
    M.mem A C ∧ M.TransitiveSet A ∧ (∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem Q T) := by
  obtain_dep ⟨Y, E, hy, he, ha, hq⟩ := h
  have hYC := hC .pair U U U hU hU hU Y hy
  have hEC := hC .diff U U U hU hU hU E (fun x => iff_of_false (he x) (fun h => h.2 h.1))
  obtain_dep ⟨A', hAC, ha'⟩ := hC.union_l hKP hU hYC
  have eq := hKP.1.eq_of_same_members A' A (fun x => (ha' x).trans (ha x).symm)
  subst A'
  have haT : M.TransitiveSet A := fun x hx y hyx => (ha y).mpr (Or.inl (((ha x).mp hx).elim
    (fun hx => hu x hx y hyx) (fun hx => (((hy x).mp hx).elim id id) ▸ hyx)))
  obtain_dep ⟨X, hXC, hx, _, hAX⟩ := rd_bounded_enclosed_l hKP hC hAC haT hAC (fun _ h => h)
  obtain_dep ⟨Z, hZC, hz, _, hUZ⟩ := rd_bounded_enclosed_l hKP hC hU hu hU (fun _ h => h)
  obtain_dep ⟨F, hFC, hf, _, hEF⟩ := rd_bounded_enclosed_l hKP hC hU hu hEC (fun x hx => (he x hx).elim)
  let ρ : Env M 3 := ⟨Fin.cases U (Fin.cases R (fun _ => E)), fun _ => U⟩
  exact ⟨hAC, haT, rw_rel_enclosed_l hKP hC hc rw_append_s ρ
    (Fin.cases ⟨Z, hZC, hz, hUZ⟩ (Fin.cases hR (fun _ => ⟨F, hFC, hf, hEF⟩))) ⟨X, hXC, hx, hAX⟩
    (hq.congr_l fun x y => (rw_append_sat_l hKP.1 ρ x y).symm)⟩

theorem rw_successor_local_l (hKP : M.Models KP) {C U R V S : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hU : M.mem U C) (hu : M.TransitiveSet U)
    (hR : ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem R T) (h : Rw_successor_d U R V S) :
    ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ Rw_successor_cert_d B U R V S ∧
      (∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem V T) ∧
      (∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem S T) := by
  obtain_dep ⟨A, Q, ha, P, hp, hf⟩ := h
  obtain_dep ⟨hAC, haT, hQ⟩ := rw_adjoin_local_l hKP hC hc hU hu hR ha
  obtain_dep ⟨X, hXC, hx, _, hAX⟩ := rd_bounded_enclosed_l hKP hC hAC haT hAC (fun _ h => h)
  obtain_dep ⟨D, hDC, hdT, hd, hV, hS⟩ := rw_fold_local_l hKP hC hc hAC haT rd_menu_l hp hQ ⟨X, hXC, hx, hAX⟩ hQ hf
  obtain_dep ⟨Y, E, hy, he, ha, hq⟩ := ha
  have hYC := hC .pair U U U hU hU hU Y hy
  have hEC := hC .diff U U U hU hU hU E (fun x => iff_of_false (he x) (fun h => h.2 h.1))
  have hPC := rw_domain_closed_l hKP hC hAC hp
  have hA := rd_transitive_enclosed_l hKP hC hAC haT
  have hP := rd_triples_enclosed_l hKP hC hAC haT hPC (by
    intro p hpP; obtain_dep ⟨a, ha, b, hb, c, hc, h⟩ := (hp p).mp hpP; exact_pack ⟨a, b, c, ha, hb, hc, h⟩)
  obtain_dep ⟨Y', hyC, hyT, _, hYY'⟩ := rd_bounded_enclosed_l hKP hC hAC haT hYC (fun x hx => (ha x).mpr (Or.inr hx))
  obtain_dep ⟨E', heC, heT, _, hEE'⟩ := rd_bounded_enclosed_l hKP hC hAC haT hEC (fun x hx => (he x hx).elim)
  have hD := rd_transitive_enclosed_l hKP hC hDC hdT
  obtain_dep ⟨B, hBC, hbT, _, hb⟩ := rd_finite_enclosed_l hKP hC hU hu [A, Q, P, Y, E, D] (by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h
    · exact h ▸ hA
    · exact h ▸ hQ
    · exact h ▸ hP
    · exact h ▸ ⟨Y', hyC, hyT, hYY'⟩
    · exact h ▸ ⟨E', heC, heT, hEE'⟩
    · exact h ▸ hD)
  exact_pack ⟨B, hBC, hbT, ⟨A, hb A (by simp), Q, hb Q (by simp), P, hb P (by simp),
    Y, hb Y (by simp), E, hb E (by simp), hy, he, ha, hq, hp,
    rw_fold_cert_mono_l hd (hbT D (hb D (by simp)))⟩, hV, hS⟩

/-- 微后继的同一 Σ₁ 公式可在非可容许的传递 rud 闭包内解释。 -/
theorem rw_successor_absolute_l (hKP : M.Models KP) {C : M.Domain} (hC : Rd_closed_d C)
    (hc : M.TransitiveSet C) (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 2)
    (U V : (rt_model_l C hn).Domain) (hu : M.TransitiveSet U.val)
    (hR : ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem (ρ.bound 0).val T) :
    rw_successor_s.schema.denote ρ U V ↔ Rw_successor_d U.val (ρ.bound 0).val V.val (ρ.bound 1).val := by
  let η := image_env_l Subtype.val ρ
  have matrix (B : (rt_model_l C hn).Domain) :
      rw_successor_s.matrix.toUnarySchema.denote ((ρ.push U).push V) B ↔
        Rw_successor_cert_d B.val U.val (ρ.bound 0).val V.val (ρ.bound 1).val := by
    rw [UnarySchema.denote_iff]
    apply (rt_model_delta_l hc hn rw_successor_s.matrix.delta0 _).trans
    have read := rw_successor_matrix_l hKP η U.val V.val B.val
    rw [UnarySchema.denote_iff] at read
    apply Iff.trans ?_ read
    exact Formula.closed_env_l _ rw_successor_s.matrix.code.closed
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  rw [S1_binary.sat_l]
  simp only [schema_read, matrix]
  constructor
  · rintro ⟨B, h⟩; exact rw_successor_cert_sound_l h
  · intro h
    obtain_dep ⟨B, hBC, _, hb, _⟩ := rw_successor_local_l hKP hC hc U.property hu hR h
    exact ⟨⟨B, hBC⟩, hb⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_LocalSuccessor
