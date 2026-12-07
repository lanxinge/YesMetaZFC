import YesMetaZFC.Model.Forcing.TwoStep.Presentation
import YesMetaZFC.Model.Forcing.Names.PairConstruction
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Projection
import YesMetaZFC.Model.Forcing.CCC.Basic

section _merged_0_IndexSyntax
/-! # 二步反链的泛型索引名称

索引名称收集首坐标被接受的旧二步条件；伴随图把它们映到解释后的第二坐标。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Step_idx_entry_d / step_idx_entry_m (b D a p) in M :=
  ⟪∃ x s, x ∈ D ∧ kpair_sat_l(x, p, s) ∧ check_sat_l(b, x, a)⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Step_graph_entry_d / step_graph_entry_m (B b D a p) in M :=
  ⟪∃ x s c, x ∈ D ∧ kpair_sat_l(x, p, s) ∧ check_sat_l(b, x, c) ∧ nkpair_sat_l(B, c, s, a)⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Step_index_d[M] / step_index_m (B b D t g) in M :=
  ⟪(∀ a p, entry_sat_l(a, p, t) ↔ step_idx_entry_sat_l(b, D, a, p)) ∧ (∀ x s, entry_sat_l(x, s, g) ↔
    step_graph_entry_sat_l(B, b, D, x, s))⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_IndexSyntax

section _merged_1_Index
/-! # 泛型索引及第二坐标图的实际名称构造 -/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S D : M.Domain}

theorem step_index_l (hZF : M.Models ZF) (h : Two_step_d M B R z b A T W C S)
    (hd : M.MemberSubset D C) : ∃ t g, Name_d M B t ∧ Name_d M B g ∧ Step_index_d M B b D t g := by
  obtain_dep ⟨X, hX, hx⟩ := check_image_l hZF h.base D
  let ρ : Env M 2 := (⟨fun _ => b, fun _ => b⟩ : Env M 1).push D
  let φ : BinarySchema 2 := { code := closedₛ step_idx_entry_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ a p : φ.denote ρ a p ↔ ∃ x s, M.mem x D ∧ KPair_d M x p s ∧ Check_d M b x a :=
    readₛ step_idx_entry_sat_l hZF.1 _ _ _ _ _
  obtain_dep ⟨t, ht, _, he⟩ := name_comp_l M hZF φ ρ B X hx
  have htE a p : Entry_d M a p t ↔ ∃ x s, M.mem x D ∧ KPair_d M x p s ∧ Check_d M b x a := by
    refine (he a p).trans ⟨fun hh => (hφ a p).mp hh.2.2, ?_⟩
    rintro ⟨x, s, hxd, hxp, hxa⟩
    exact ⟨(hX a).mpr ⟨x, hxd, hxa⟩, ((two_step_mem_l h hxp).mp (hd x hxd)).2.1.1,
      (hφ a p).mpr ⟨x, s, hxd, hxp, hxa⟩⟩
  let η : Env M 2 := (⟨fun _ => B, fun _ => B⟩ : Env M 1).push b
  let ψ : BinarySchema 2 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (kpair_m (.bound 4) (.bound 2) (.bound 1))
      (.conj (check_m (.bound 5) (.bound 4) .newest) (nkpair_m (.bound 6) .newest (.bound 1) (.bound 3)))))) }
  have hψ x a : ψ.denote η x a ↔ ∃ p s c, KPair_d M x p s ∧ Check_d M b x c ∧ Nkpair_d M B c s a := by
    simp only [schema_eval, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1, check_sat_l M hZF.1, nkpair_sat_l M hZF.1]
    rfl
  obtain ⟨Y, hY⟩ := ZF.exists_functionalImageOn hZF ψ η D (fun x hxD => by
    obtain_dep ⟨p, s, hxp, _⟩ := (h.conditions x).mp (hd x hxD)
    obtain_dep ⟨c, hc, _, _⟩ := zf_check_l M hZF h.base x
    obtain_dep ⟨a, ha⟩ := nkpair_l M hZF B c s
    exact ⟨a, (hψ x a).mpr ⟨p, s, c, hxp, hc, ha⟩⟩) (fun x _ a a' ha ha' => by
    obtain_dep ⟨p, s, c, hxp, hc, ha⟩ := (hψ x a).mp ha
    obtain_dep ⟨p', s', c', hxp', hc', ha'⟩ := (hψ x a').mp ha'
    obtain_dep ⟨_, he⟩ := kpair_injective_l M hxp hxp'
    subst s'
    have he := check_unique_l M hZF.1 (check_ind_l M hZF) b x c c' hc hc'
    subst c'
    exact nkpair_unique_l M hZF.1 ha ha')
  have hn a (ha : M.mem a Y) : Name_d M B a := by
    obtain_dep ⟨x, hxD, hxa⟩ := (hY a).mp ha
    obtain_dep ⟨p, s, c, hxp, hc, ha⟩ := (hψ x a).mp hxa
    obtain_dep ⟨v, hv, hvN, _⟩ := zf_check_l M hZF h.base x
    have he := check_unique_l M hZF.1 (check_ind_l M hZF) b x v c hv hc
    exact nkpair_name_l M hZF (he ▸ hvN) ⟨W, ((two_step_mem_l h hxp).mp (hd x hxD)).1, h.closed⟩ ha
  let ν := η.push D
  let χ : BinarySchema 3 := { code := closedₛ step_graph_entry_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hχ a p : χ.denote ν a p ↔ ∃ x s c, M.mem x D ∧ KPair_d M x p s ∧ Check_d M b x c ∧ Nkpair_d M B c s a :=
    readₛ step_graph_entry_sat_l hZF.1 _ _ _ _ _ _
  obtain_dep ⟨g, hg, _, hgE⟩ := name_comp_l M hZF χ ν B Y hn
  refine_pack ⟨t, g, ht, hg, htE, fun a p => (hgE a p).trans ⟨fun hh => (hχ a p).mp hh.2.2, ?_⟩⟩
  rintro ⟨x, s, c, hxD, hxp, hc, ha⟩
  exact ⟨(hY a).mpr ⟨x, hxD, (hψ x a).mpr ⟨p, s, c, hxp, hc, ha⟩⟩,
    ((two_step_mem_l h hxp).mp (hd x hxD)).2.1.1, (hχ a p).mpr ⟨x, s, c, hxD, hxp, hc, ha⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Index

section _merged_2_IndexCountable
/-! # 二步反链在第一扩张中的可数索引集

第二坐标图是从被接受索引集到第二偏序反链的实际单射。第二坐标的共同加强
提升为二步共同加强，所以原反链排除重复索引及相容的不同像。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S D t g : M.Domain}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) {U} (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U

theorem step_index_countable_l (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    (hd : Antichain_d M C S C D) (htg : Step_index_d M B b D t g)
    (e : M.Domain → (E).Domain) (hi : Function.Injective e)
    (he : ∀ x c, Check_d M b x c → Qval_d M B R z U c (e x))
    {Q V I G ν : (E).Domain} (hQ : Qval_d M B R z U A Q) (hV : Qval_d M B R z U T V)
    (ht : Qval_d M B R z U t I) (hg : Qval_d M B R z U g G) (hp : ∀ v, v ∈ Q → Entry_d E v v V)
    (hc : Ccc_d E (kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)) ν Q V Q) :
    (E).CardinalLessOrEqual (kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)) I ν := by
  have hE := preserves_zf_l O hZF hU
  let J := kpair_interpretation_l E hE.1 (KP.exists_pair (ZF.modelsKP hE))
  have hsn {x p s} (hx : M.mem x D) (hxp : KPair_d M x p s) : Name_d M B s :=
    ⟨W, ((two_step_mem_l h hxp).mp (hd.1 x hx).1).1, h.closed⟩
  have member y : y ∈ I ↔ ∃ x p s, M.mem x D ∧ KPair_d M x p s ∧ U p ∧ e x = y := by
    constructor
    · intro hy
      obtain_dep ⟨a, p, hap, hp, hay⟩ := (qval_mem_l O hZF hU ht).mp hy
      obtain_dep ⟨x, s, hx, hxp, hxa⟩ := (htg.1 a p).mp hap
      exact_pack ⟨x, p, s, hx, hxp, hp, qval_unique_l (he x a hxa) hay⟩
    · rintro ⟨x, p, s, hx, hxp, hp, rfl⟩
      obtain_dep ⟨a, hxa, _, _⟩ := zf_check_l M hZF h.base x
      exact (qval_mem_l O hZF hU ht).mpr ⟨a, p, (htg.1 a p).mpr ⟨x, s, hx, hxp, hxa⟩, hp, he x a hxa⟩
  have graph y : y ∈ G ↔ ∃ x p s v, M.mem x D ∧ KPair_d M x p s ∧ U p ∧
      Qval_d M B R z U s v ∧ KPair_d E y (e x) v := by
    constructor
    · intro hy
      obtain_dep ⟨a, p, hap, hp, hay⟩ := (qval_mem_l O hZF hU hg).mp hy
      obtain_dep ⟨x, s, c, hx, hxp, hxc, hcs⟩ := (htg.2 a p).mp hap
      obtain_dep ⟨v, hsv⟩ := name_value_l (R := R) (z := z) (U := U) (hsn hx hxp)
      exact_pack ⟨x, p, s, v, hx, hxp, hp, hsv, nkpair_val_l O hZF hU hcs (he x c hxc) hsv hay⟩
    · rintro ⟨x, p, s, v, hx, hxp, hp, hsv, hy⟩
      obtain_dep ⟨c, hxc, hcn, _⟩ := zf_check_l M hZF h.base x
      obtain_dep ⟨a, hcs⟩ := nkpair_l M hZF B c s
      obtain_dep ⟨y', hay⟩ := name_value_l (R := R) (z := z) (U := U) (nkpair_name_l M hZF hcn (hsn hx hxp) hcs)
      have heq := kpair_unique_l E hE.1 (nkpair_val_l O hZF hU hcs (he x c hxc) hsv hay) hy
      exact (qval_mem_l O hZF hU hg).mpr ⟨a, p, (htg.2 a p).mpr ⟨x, s, c, hx, hxp, hxc, hcs⟩, hp, heq ▸ hay⟩
  have edge a v : Entry_d E a v G ↔ ∃ x p s, M.mem x D ∧ KPair_d M x p s ∧ U p ∧ e x = a ∧ Qval_d M B R z U s v := by
    constructor
    · rintro ⟨y, hy, hyG⟩
      obtain_dep ⟨x, p, s, w, hx, hxp, hp, hsw, hy'⟩ := (graph y).mp hyG
      obtain_dep ⟨ha, hv⟩ := kpair_injective_l E hy' hy
      exact_pack ⟨x, p, s, hx, hxp, hp, ha, hv ▸ hsw⟩
    · rintro ⟨x, p, s, hx, hxp, hp, rfl, hsv⟩
      obtain_dep ⟨y, hy⟩ := J.total (e x) v
      exact ⟨y, hy, (graph y).mpr ⟨x, p, s, v, hx, hxp, hp, hsv, hy⟩⟩
  have value {x p s v} (hx : M.mem x D) (hxp : KPair_d M x p s) (hp : U p) (hsv : Qval_d M B R z U s v) : v ∈ Q :=
    (qval_mem_forcing_l O hZF hU hsv hQ).mp ⟨p, hp, ((two_step_mem_l h hxp).mp (hd.1 x hx).1).2.2⟩
  have old_eq {x p s y q a v w} (hx : M.mem x D) (hy : M.mem y D)
      (hxp : KPair_d M x p s) (hyq : KPair_d M y q a) (hp : U p) (hq : U q)
      (hsv : Qval_d M B R z U s v) (haw : Qval_d M B R z U a w)
      (hvw : Cmp_d E Q V Q v w) : x = y := by
    obtain_dep ⟨r, hrv, hrw⟩ := hvw
    obtain_dep ⟨j, _, _, _, _, _, hjx, hjy⟩ := two_step_common_l O hZF hU h L hQ hV
      (hd.1 x hx).1 (hd.1 y hy).1 hxp hyq hp hq hsv haw hrv.1 hrv.2.2 hrw
    exact hd.2 x y hx hy ⟨j, hjx, hjy.2.2⟩
  have hF : (E).IsSetFunctionFromTo J G I Q := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      obtain_dep ⟨x, _, _, v, _, _, _, _, hy⟩ := (graph y).mp hy
      exact ⟨e x, v, hy⟩
    · intro x v w hxv hxw
      obtain_dep ⟨a, p, s, ha, hap, _, hax, hsv⟩ := (edge x v).mp hxv
      obtain_dep ⟨b, q, t, _, hbq, _, hbx, htw⟩ := (edge x w).mp hxw
      have heq := hi (hax.trans hbx.symm)
      subst b
      have heq := (kpair_injective_l M hap hbq).2
      subst t
      exact qval_unique_l hsv htw
    · intro x
      constructor
      · intro hx
        obtain_dep ⟨a, p, s, ha, hap, hp, rfl⟩ := (member x).mp hx
        obtain_dep ⟨v, hsv⟩ := name_value_l (R := R) (z := z) (U := U) (hsn ha hap)
        exact ⟨v, (edge _ _).mpr ⟨a, p, s, ha, hap, hp, rfl, hsv⟩⟩
      · rintro ⟨v, hxv⟩
        obtain_dep ⟨a, p, s, ha, hap, hp, hax, _⟩ := (edge x v).mp hxv
        exact (member x).mpr ⟨a, p, s, ha, hap, hp, hax⟩
    · intro x hx
      obtain_dep ⟨a, p, s, ha, hap, hp, rfl⟩ := (member x).mp hx
      obtain_dep ⟨v, hsv⟩ := name_value_l (R := R) (z := z) (U := U) (hsn ha hap)
      exact ⟨v, value ha hap hp hsv, (edge _ _).mpr ⟨a, p, s, ha, hap, hp, rfl, hsv⟩⟩
  obtain_dep ⟨K, hK⟩ := ZF.exists_range_of_setFunction hE J hF.1 hF.2.1
  have hInj : (E).IsSetInjectionFromTo J G I K := by
    refine ⟨⟨hF.1, hF.2.1, fun x hx => ?_⟩, fun x y v hx hy => ?_⟩
    · obtain_dep ⟨v, _, hxv⟩ := hF.2.2 x hx
      exact ⟨v, (hK v).mpr ⟨x, hxv⟩, hxv⟩
    · obtain_dep ⟨a, p, s, ha, hap, hpU, hax, hsv⟩ := (edge x v).mp hx
      obtain_dep ⟨b, q, t, hb, hbq, hqU, hby, htv⟩ := (edge y v).mp hy
      have hvQ := value ha hap hpU hsv
      have heq := old_eq ha hb hap hbq hpU hqU hsv htv
        ⟨v, ⟨hvQ, fun he => KP.mem_irrefl_d (ZF.modelsKP hE) Q (he ▸ hvQ), hp v hvQ⟩, hp v hvQ⟩
      exact hax.symm.trans ((congrArg e heq).trans hby)
  have ha : Antichain_d E Q V Q K := by
    refine ⟨fun v hv => ?_, fun v w hv hw hvw => ?_⟩
    · obtain_dep ⟨x, hx⟩ := (hK v).mp hv
      have hvQ := hF.output_mem_of_pairMember hx
      exact ⟨hvQ, fun he => KP.mem_irrefl_d (ZF.modelsKP hE) Q (he ▸ hvQ)⟩
    · obtain_dep ⟨x, hx⟩ := (hK v).mp hv
      obtain_dep ⟨y, hy⟩ := (hK w).mp hw
      obtain_dep ⟨a, p, s, ha, hap, hpU, _, hsv⟩ := (edge x v).mp hx
      obtain_dep ⟨b, q, t, hb, hbq, hqU, _, htw⟩ := (edge y w).mp hy
      have heq := old_eq ha hb hap hbq hpU hqU hsv htw hvw
      subst b
      have heq := (kpair_injective_l M hap hbq).2
      subst t
      exact qval_unique_l hsv htw
  obtain_dep ⟨f, hf⟩ := hc K ha
  exact ZF.exists_compositionInjection hE J hInj hf

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_IndexCountable
