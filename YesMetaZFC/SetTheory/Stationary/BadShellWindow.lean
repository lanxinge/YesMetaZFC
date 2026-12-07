import YesMetaZFC.SetTheory.Stationary.CountableCompatibility
import YesMetaZFC.SetTheory.Stationary.FullCompatibility
import YesMetaZFC.SetTheory.Stationary.BadShellAbsolute

section _merged_0_CountableCompatibilityAbsolute
/-! # 低秩相容性与实际共同加强的绝对性

完整条件判据由支撑的真实秩界和 club 量词覆盖读取；加强序只涉及已有集合的成员。
共同加强属于指定低秩塔，因而其存在性也能双向运输。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local_alias "𝒩" => rt_model_l N nn
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "J" => kp_pair_l (ZF.modelsKP native)
include hZF trans native

variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

theorem ct_cond_native_l (w W a : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (ha : M.mem a.val V) :
    Ct_cond_d J w W a ↔ Ct_cond_d I w.val W.val a.val := by
  have count (z : (𝒩).Domain) (hz : M.mem z.val a.val) :
      (𝒩).CardinalLessOrEqual J z w ↔ M.CardinalLessOrEqual I z.val w.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases z (fun _ => w),fun _ => w⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
      (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1)
        (v_transitive_l I rank a.val ha z.val hz) hw)
  have full := ft_cond_native_l hZF trans nn native limit rank cover w W a hω hw ha
  exact and_congr full ⟨fun h z hz => (count ⟨z,trans a.val a.property z hz⟩ hz).mp (h _ hz),
    fun h z hz => (count z hz).mpr (h z.val hz)⟩

/-- 对任意给定低秩塔，目标的相容性见证就是背景中的真实共同加强。 -/
theorem ct_compatible_native_l (w W a b : (𝒩).Domain) (hω : M.IsOmega w.val)
    (hw : M.mem w.val V) (hW : M.mem W.val V) :
    Ct_compatible_d J w W a b ↔ Ct_compatible_d I w.val W.val a.val b.val := by
  constructor
  · rintro ⟨c,hc,ca,cb⟩
    exact ⟨c.val,(ct_cond_native_l hZF trans nn native limit rank cover w W c hω hw
      (v_transitive_l I rank W.val hW c.val hc.1.1)).mp hc,
      (ft_le_native_l hZF trans nn native c a).mp ca,(ft_le_native_l hZF trans nn native c b).mp cb⟩
  · rintro ⟨c,hc,ca,cb⟩
    have hcV := v_transitive_l I rank W.val hW c hc.1.1
    exact ⟨⟨c,cover c hcV⟩,(ct_cond_native_l hZF trans nn native limit rank cover w W _ hω hw hcV).mpr hc,
      (ft_le_native_l hZF trans nn native _ a).mpr ca,(ft_le_native_l hZF trans nn native _ b).mpr cb⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableCompatibilityAbsolute

section _merged_1_BadShellWindow
/-! # 同一 Woodin 强目标中的实际坏壳与 club 检验

直接消费已构造的强目标：坏壳集合、有限列空间及原平稳判据都使用字面相同的对象。
这一步把一般绝对性定理落实到坏壳反证的真实实例。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 从同一实际强性见证生成目标内坏壳集合，完整平稳判据与背景等价。 -/
theorem bh_strong_window_l {ω κ L X R₀ A₀ V N S₀ B₀ i κ' K U E : M.Domain}
    (hω : M.IsOmega ω) (strong : Wd_closed_strength_d hZF ω κ L X R₀ A₀ V N S₀ B₀ i κ')
    (rank : V_d I L V) (limit : M.IsLimitOrdinal L) (hκL : M.mem κ L) (hωL : M.mem ω L)
    (rankK : V_d I κ K) (power : M.IsPowerSetOf U K) (subE : M.MemberSubset E K) :
    ∃ A S, M.mem A V ∧ M.mem S V ∧ Bh_badset_d I ω κ K U E A ∧ Fseq_space_d I ω U S ∧
      Rr_truth_d I (n := 5) N S₀
        (bh_badset_m (𝒞 := kpair_convention_l) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
        (Fin.cases A (Fin.cases E (Fin.cases U (Fin.cases K (Fin.cases κ (fun _ => ω)))))) ∧
      (Rr_truth_d I (n := 3) N S₀
        (cs_stationary_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest)
        (Fin.cases A (Fin.cases S (Fin.cases U (fun _ => ω)))) ↔ Cs_stationary_d I ω U S A) := by
  obtain_dep ⟨A,bad⟩ := bh_badset_exists_l I hZF ω κ K U E
  obtain_dep ⟨S,space⟩ := ZF.fseq_space_exists_l I hZF hω U
  have hkV := ZF.v_ordinal_mem_l I hZF rank hκL
  have hwV := ZF.v_ordinal_mem_l I hZF rank hωL
  have hKV := ZF.v_mem_l I hZF rankK rank hκL
  have hUV := v_power_mem_l I rank limit hKV power
  have hEV := v_subset_mem_l I rank hKV subE
  have hAV := bad.rank_l I hZF limit rank hUV
  have hSV := ZF.v_fseq_mem_l I hZF rank limit hω hwV hUV space
  obtain_dep ⟨_,_,_,mn,_,_,zn⟩ := strong.models
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω,strong.omega_mem⟩⟩
  let 𝒩 := rt_model_l N nn
  have native := ZFC.models_zf_l (zn.membership_l I hZF hω mn nn)
  let J := kp_pair_l (ZF.modelsKP native)
  let w : (𝒩).Domain := ⟨ω,strong.omega_mem⟩
  let k : (𝒩).Domain := ⟨κ,strong.cover κ hkV⟩
  let v : (𝒩).Domain := ⟨K,strong.cover K hKV⟩
  let u : (𝒩).Domain := ⟨U,strong.cover U hUV⟩
  let e : (𝒩).Domain := ⟨E,strong.cover E hEV⟩
  let a : (𝒩).Domain := ⟨A,strong.cover A hAV⟩
  let s : (𝒩).Domain := ⟨S,strong.cover S hSV⟩
  have inside := (bh_badset_native_l hZF strong.transitive nn native limit rank strong.cover w k v u e a
    hω hwV strong.critical.ordinal hkV hUV).mpr bad
  let φ : Formula 1 6 := bh_badset_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env 𝒩 6 := ⟨Fin.cases a (Fin.cases e (Fin.cases u (Fin.cases v (Fin.cases k (fun _ => w))))),fun _ => a⟩
  have truth : Formula.satisfies ρ φ := (bh_badset_sat_l J native.1 ρ _ _ _ _ _ _).mpr inside
  have rr := (rr_truth_native_l I mn.1.2.1 φ (by simp -implicitDefEqProofs [φ]) ρ.bound).mpr
    ((smem_formula_l I mn nn φ ρ).mp truth)
  have values : (fun j => (ρ.bound j).val) =
      Fin.cases A (Fin.cases E (Fin.cases U (Fin.cases K (Fin.cases κ (fun _ => ω))))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  rw [values] at rr
  let ψ : Formula 1 4 := cs_stationary_m (𝒞 := kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest
  let η : Env 𝒩 4 := ⟨Fin.cases a (Fin.cases s (Fin.cases u (fun _ => w))),fun _ => a⟩
  have read := cw_countable_stationary_l hZF limit rank strong.cover strong.transitive nn hω hwV
    η (.bound 3) (.bound 2) (.bound 1) .newest rfl hUV
  have valueη : (fun j => (η.bound j).val) = Fin.cases A (Fin.cases S (Fin.cases U (fun _ => ω))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  have comparison := (rr_truth_native_l I mn.1.2.1 ψ (by simp -implicitDefEqProofs [ψ]) η.bound).trans
    ((smem_formula_l I mn nn ψ η).symm.trans read)
  rw [valueη] at comparison
  exact_pack ⟨A,S,hAV,hSV,bad,space,rr,comparison⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_BadShellWindow
