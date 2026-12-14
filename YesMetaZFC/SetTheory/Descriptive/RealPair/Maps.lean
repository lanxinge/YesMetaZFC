import YesMetaZFC.SetTheory.Descriptive.Game.Closed
import YesMetaZFC.SetTheory.Descriptive.Topology.Continuous
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 实数配对的重括号

(x,(y,w)) 与 ((x,y),w) 的转换逐坐标进行，并保持前缀包含。
因此闭关系的重括号仍闭，可把两个 Baire 见证合并成一个。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Ac_d / ac_m (ω J D p q) in M using I :=
  ⟪∃ x y w u v, Formula.satisfies_isFunctionFromTo_iff(x, D, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(y,
    D, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(w, D, ω) ∧ Formula.satisfies_isFunctionFromTo_iff(u, D,
    ω) ∧ Formula.satisfies_isFunctionFromTo_iff(v, D, ω) ∧ Rp_d(J, y, w, u) ∧ Rp_d(J, x, u, p) ∧ Rp_d(J, x,
    y, v) ∧ Rp_d(J, v, w, q)⟫

theoremₛ ac_exists_l (hZF : M.Models ZF) {ω J D p} (hJ : Npair_d I ω J) (hp : M.IsSetFunctionFromTo I p D ω) :
    ∃ q, M.IsSetFunctionFromTo I q D ω ∧ Ac_d I ω J D p q := by
  obtain_dep ⟨x, u, hx, hu, hxu⟩ := rp_decode_l I hZF hJ hp
  obtain_dep ⟨y, w, hy, hw, hyw⟩ := rp_decode_l I hZF hJ hu
  obtain_dep ⟨v, hv, hxy⟩ := rp_exists_l I hZF hJ hx hy
  obtain_dep ⟨q, hq, hvw⟩ := rp_exists_l I hZF hJ hv hw
  exact_pack ⟨q, hq, x, y, w, u, v, hx, hy, hw, hu, hv, hyw, hxu, hxy, hvw⟩

theoremₛ ac_unique_l (hE : Extensional M) {ω J D p q r} (hJ)
    (h : Ac_d I ω J D p q) (k : Ac_d I ω J D p r) : q = r := by
  obtain_dep ⟨x, y, w, u, v, hx, hy, hw, hu, _, hyw, hxu, hxy, hvw⟩ := h
  obtain_dep ⟨x', y', w', u', v', hx', hy', hw', hu', _, hyw', hxu', hxy', hvw'⟩ := k
  obtain_dep ⟨ex, eu⟩ := rp_injective_l I hE hJ hx hu hx' hu' hxu hxu'
  subst x' u'
  obtain_dep ⟨ey, ew⟩ := rp_injective_l I hE hJ hy hw hy' hw' hyw hyw'
  subst y' w'
  have ev := rp_unique_l I hE hxy hxy'
  subst v'
  balance [rp_unique_l]

theoremₛ ac_sub_l {ω J D D' p q r s} (hJ h) (k : Ac_d I ω J D' r s) (hp : M.MemberSubset p r) : M.MemberSubset q s := by
  obtain_dep ⟨x, y, w, u, v, hx, hy, hw, hu, hv, hyw, hxu, hxy, hvw⟩ := h
  obtain_dep ⟨x', y', w', u', v', _, _, _, _, _, hyw', hxu', hxy', hvw'⟩ := k
  obtain_dep ⟨hxx, huu⟩ := (rp_subset_l I hJ hx hu hxu hxu').mp hp
  obtain_dep ⟨hyy, hww⟩ := (rp_subset_l I hJ hy hw hyw hyw').mp huu
  exact (rp_subset_l I hJ hv hw hvw hvw').mpr ⟨(rp_subset_l I hJ hx hy hxy hxy').mpr ⟨hxx, hyy⟩, hww⟩

theoremₛ ac_closed_l (hZF) {ω A B J C} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ) (hC : Cl_d A B C) : ∃ D,
      Cl_d A B D ∧ ∀ p, M.mem p D ↔ M.mem p B ∧ ∃ q, M.mem q B ∧ Ac_d I ω J ω p q ∧ M.mem q C := by
  obtainₛ D, hD := ⟪p ∈ B | ∃ q ∈ B, Ac_d(ω, J, ω, p, q) ∧ q ∈ C⟫ using I
  obtain_dep ⟨_, U, hU, ho⟩ := hC
  obtain_dep ⟨V, hV⟩ := cm_exists_l (ZF.modelsKP hZF) B D
  refine ⟨D, ⟨fun p hp => ((hD p).mp hp).1, V, hV, ⟨fun p hp => ((hV p).mp hp).1, ?_⟩⟩, hD⟩
  intro p hp
  obtain_dep ⟨hpB, hpD⟩ := (hV p).mp hp
  have hpf := (hB.2 p).mp hpB
  obtain_dep ⟨q, hqf, hq⟩ := ac_exists_l I hZF hJ hpf
  have hqB := (hB.2 q).mpr hqf
  obtain_dep ⟨r, hrA, hrq, near⟩ := ho.2 q ((hU q).mpr ⟨hqB, fun h => hpD ((hD p).mpr ⟨hpB, q, hqB, hq, h⟩)⟩)
  obtain_dep ⟨n, hn, hrf⟩ := (hA r).mp hrA
  obtain_dep ⟨s, hsf, hs, _⟩ := ds_prefix_l I hZF hB.1 hpf hn
  have hsp := (ds_restrict_iff_l I hsf hpf.1).mp hs
  obtain_dep ⟨t, htf, hst⟩ := ac_exists_l I hZF hJ hsf
  have etr := ((ds_restrict_iff_l I htf hqf.1).mpr (ac_sub_l I hJ hst hq hsp)).eq hZF.1
    ((ds_restrict_iff_l I hrf hqf.1).mpr hrq)
  refine ⟨s, (hA s).mpr ⟨n, hn, hsf⟩, hsp, fun u hu hsu => (hV u).mpr ⟨hu, fun hud => ?_⟩⟩
  obtain_dep ⟨_, v, hvB, huv, hvC⟩ := (hD u).mp hud
  exact ((hU v).mp (near v hvB (etr ▸ ac_sub_l I hJ hst huv hsu))).2 hvC

end YesMetaZFC.SetTheory.Descriptive

/-! ## 通用集构造所用的实际连续图：逆重括号、对角与第一投影 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ ai_exists_l (hZF : M.Models ZF) {ω J D q} (hJ : Npair_d I ω J) (hq : M.IsSetFunctionFromTo I q D ω) :
    ∃ p, M.IsSetFunctionFromTo I p D ω ∧ Ac_d I ω J D p q := by
  obtain_dep ⟨v, w, hv, hw, hvw⟩ := rp_decode_l I hZF hJ hq
  obtain_dep ⟨x, y, hx, hy, hxy⟩ := rp_decode_l I hZF hJ hv
  obtain_dep ⟨u, hu, hyw⟩ := rp_exists_l I hZF hJ hy hw
  obtain_dep ⟨p, hp, hxu⟩ := rp_exists_l I hZF hJ hx hu
  exact_pack ⟨p, hp, x, y, w, u, v, hx, hy, hw, hu, hv, hyw, hxu, hxy, hvw⟩

theoremₛ ai_sub_l {ω J D D' p q r s} (hJ)
    (h : Ac_d I ω J D p q) (k : Ac_d I ω J D' r s) (hq : M.MemberSubset q s) : M.MemberSubset p r := by
  obtain_dep ⟨x, y, w, u, v, hx, hy, hw, hu, hv, hyw, hxu, hxy, hvw⟩ := h
  obtain_dep ⟨x', y', w', u', v', _, _, _, _, _, hyw', hxu', hxy', hvw'⟩ := k
  obtain_dep ⟨hvv, hww⟩ := (rp_subset_l I hJ hv hw hvw hvw').mp hq
  obtain_dep ⟨hxx, hyy⟩ := (rp_subset_l I hJ hx hy hxy hxy').mp hvv
  exact (rp_subset_l I hJ hx hu hxu hxu').mpr ⟨hxx, (rp_subset_l I hJ hy hw hyw hyw').mpr ⟨hyy, hww⟩⟩

theoremₛ ai_unique_l (hE : Extensional M) {ω J D p q r} (hJ h) (k : Ac_d I ω J D r q) : p = r :=
  hE.eq_of_same_members p r (fun x => ⟨ai_sub_l I hJ h k (fun _ => id) x, ai_sub_l I hJ k h (fun _ => id) x⟩)

theoremₛ ai_graph_l (hZF) {ω A B J} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ) : ∃ f, Cont_d I A B f ∧
      ∀ q p, M.PairMember I q p f ↔ M.mem q B ∧ Ac_d I ω J ω p q := by
  obtainₛ f, hf, ep := ⟪q ∈ B ↦ p ∈ B | Ac_d(ω, J, ω, p, q)⟫ using I
  case total => exact fun q hq => (ai_exists_l I hZF hJ ((hB.2 q).mp hq)).imp fun p h => h.2
  case unique => exact fun _ _ _ _ h k => ai_unique_l I hZF.1 hJ h k
  case bound =>
    intro q p hq h
    obtain_dep ⟨r, hr, hk⟩ := ai_exists_l I hZF hJ ((hB.2 q).mp hq)
    exact ai_unique_l I hZF.1 hJ hk h ▸ (hB.2 r).mpr hr
  refine ⟨f, ⟨hf, fun q p s hqp hs hsp => ?_⟩, ep⟩
  obtain_dep ⟨n, hn, hs⟩ := (hA s).mp hs
  have hq := (hB.2 q).mp (hf.input_mem_of_pairMember hqp)
  have hp := (hB.2 p).mp (hf.output_mem_of_pairMember hqp)
  obtain_dep ⟨t, ht, hr, _⟩ := ds_prefix_l I hZF hB.1 hq hn
  have htq := (ds_restrict_iff_l I ht hq.1).mp hr
  obtain_dep ⟨u, hu, hut⟩ := ai_exists_l I hZF hJ ht
  have eu := ((ds_restrict_iff_l I hu hp.1).mpr (ai_sub_l I hJ hut ((ep q p).mp hqp).2 htq)).eq hZF.1
    ((ds_restrict_iff_l I hs hp.1).mpr hsp)
  exact ⟨t, (hA t).mpr ⟨n, hn, ht⟩, htq,
    fun q' p' hqp' htq' => eu ▸ ai_sub_l I hJ hut ((ep q' p').mp hqp').2 htq'⟩

theoremₛ dg_graph_l (hZF) .. (hB hA hJ) : ∃ f, Cont_d I A B f ∧
      ∀ x y, M.PairMember I x y f ↔ M.mem x B ∧ Rp_d I J x x y := by
  obtainₛ f, hf, ep := ⟪x ∈ B ↦ y ∈ B | Rp_d(J, x, x, y)⟫ using I
  case total => exact fun x hx => (rp_exists_l I hZF hJ ((hB.2 x).mp hx) ((hB.2 x).mp hx)).imp fun y h => h.2
  case unique => exact fun _ _ _ _ h k => rp_unique_l I hZF.1 h k
  case bound => exact fun x y hx h => (hB.2 y).mpr (rp_type_l I hZF hJ ((hB.2 x).mp hx) ((hB.2 x).mp hx) h)
  refine ⟨f, ⟨hf, fun x y s hxy hs hsy => ?_⟩, ep⟩
  obtain_dep ⟨n, hn, hs⟩ := (hA s).mp hs
  have hx := (hB.2 x).mp (hf.input_mem_of_pairMember hxy)
  have hy := (hB.2 y).mp (hf.output_mem_of_pairMember hxy)
  obtain_dep ⟨t, ht, hr, _⟩ := ds_prefix_l I hZF hB.1 hx hn
  have htx := (ds_restrict_iff_l I ht hx.1).mp hr
  obtain_dep ⟨u, hu, htu⟩ := rp_exists_l I hZF hJ ht ht
  have eu := ((ds_restrict_iff_l I hu hy.1).mpr ((rp_subset_l I hJ ht ht htu ((ep x y).mp hxy).2).mpr ⟨htx, htx⟩)).eq hZF.1
    ((ds_restrict_iff_l I hs hy.1).mpr hsy)
  exact ⟨t, (hA t).mpr ⟨n, hn, ht⟩, htx, fun x' y' hxy' htx' =>
    eu ▸ (rp_subset_l I hJ ht ht htu ((ep x' y').mp hxy').2).mpr ⟨htx', htx'⟩⟩

theoremₛ fst_graph_l (hZF) .. (hB hA hJ) : ∃ f, Cont_d I A B f ∧
      ∀ p x, M.PairMember I p x f ↔ M.mem p B ∧ M.mem x B ∧ ∃ y, M.mem y B ∧ Rp_d I J x y p := by
  obtainₛ f, hf, ep := ⟪p ∈ B ↦ x ∈ B | x ∈ B ∧ ∃ y ∈ B, Rp_d(J, x, y, p)⟫ using I
  case total =>
    intro p hpB
    obtain_dep ⟨x, y, hx, hy, pair⟩ := rp_decode_l I hZF hJ ((hB.2 p).mp hpB)
    exact ⟨x, ⟨(hB.2 x).mpr hx, y, (hB.2 y).mpr hy, pair⟩⟩
  case unique =>
    intro p _ x u hx hu
    obtain_dep ⟨hx, y, hy, hp'⟩ := hx
    obtain_dep ⟨hu, v, hv, hq'⟩ := hu
    exact (rp_injective_l I hZF.1 hJ ((hB.2 x).mp hx) ((hB.2 y).mp hy) ((hB.2 u).mp hu) ((hB.2 v).mp hv) hp' hq').1
  refine ⟨f, ⟨hf, fun p x s hpx hs hsx => ?_⟩, ep⟩
  obtain_dep ⟨_, hx, y, hy, pair⟩ := (ep p x).mp hpx
  obtain_dep ⟨n, hn, hs⟩ := (hA s).mp hs
  obtain_dep ⟨t, ht, hr, _⟩ := ds_prefix_l I hZF hB.1 ((hB.2 y).mp hy) hn
  obtain_dep ⟨r, hr, pr⟩ := rp_exists_l I hZF hJ hs ht
  refine ⟨r, (hA r).mpr ⟨n, hn, hr⟩, (rp_subset_l I hJ hs ht pr pair).mpr
    ⟨hsx, by balance [Iff.mp, ds_restrict_iff_l, ((hB.2 y).mp hy).1]⟩, ?_⟩
  intro p' x' hpx' hrp'
  obtain_dep ⟨_, _, y', _, pair'⟩ := (ep p' x').mp hpx'
  exact ((rp_subset_l I hJ hs ht pr pair').mp hrp').1

end YesMetaZFC.SetTheory.Descriptive
