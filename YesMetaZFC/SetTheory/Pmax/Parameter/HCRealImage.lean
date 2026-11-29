import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Collapse.RelationExistence

/-! # 共用实数的成员满模型共用遗传可数对象 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local notation "K" => ZF.modelsKP Z
local notation "L" => ZF.modelsKP W
local notation "I" => kp_pair_l K
local notation "J" => kp_pair_l L

include Z W ei ef

/-- 对象在外层有可数传递覆盖时，只需三份实数的原像，就能在内层恢复同一坍塌根。 -/
theorem kc_cover_range_l {ω z : M.Domain} (hw : N.IsOmega (e ω)) (zw : M.mem z ω)
    (reals : ∀ b, Fn0_d (e ω) (e ω) b → ∃ a, e a = b)
    {T h x : N.Domain} (cover : Kc_cover_d (e ω) T h x) : ∃ a, e a = x := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) W.1
  obtain ⟨f,g,index⟩ := kc_index_exists_l W hw
  obtain ⟨b,D,F,real,code⟩ := kc_object_encode_l W hw (mem.mpr zw) index cover
  obtain ⟨f₀,rfl⟩ := reals f index.fst
  obtain ⟨g₀,rfl⟩ := reals g index.snd
  obtain ⟨b₀,rfl⟩ := reals b real.1
  let ρ : Env M 3 := ⟨fun i => [f₀,g₀,b₀].get i,fun _ => z⟩
  let φ : UnarySchema 3 := {
    body := kc_bit_m (.bound 1) (.bound 2) (.bound 3) .newest .newest
    freeClosed := kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl }
  obtain ⟨D₀,hD⟩ := ZF.separation_exists_d Z φ ρ ω
  have bit k : Kc_bit_d f₀ g₀ b₀ k k ↔ Kc_bit_d (e f₀) (e g₀) (e b₀) (e k) (e k) := by
    let η := ρ.push k
    exact (kc_bit_sat_l Z.1 η (.bound 1) (.bound 2) (.bound 3) .newest .newest).symm.trans
      ((delta0_image_l e ei ef (kc_bit_delta_l ..) η).trans
        (kc_bit_sat_l W.1 (image_env_l e η) (.bound 1) (.bound 2) (.bound 3) .newest .newest))
  have dom k : M.mem k D₀ ↔ N.mem (e k) D := by
    refine (hD k).trans ⟨fun ⟨kw,h⟩ => (code.2.1 (e k) (mem.mpr kw)).mpr ((bit k).mp ?_),fun h => ?_⟩
    · exact (kc_bit_sat_l Z.1 (ρ.push k) (.bound 1) (.bound 2) (.bound 3) .newest .newest).mp h
    · have kw := mem.mp (code.1 (e k) h)
      exact ⟨kw,(kc_bit_sat_l Z.1 (ρ.push k) (.bound 1) (.bound 2) (.bound 3) .newest .newest).mpr
        ((bit k).mpr ((code.2.1 (e k) (mem.mpr kw)).mp h))⟩
  have de : e D₀ = D := W.1.eq_of_same_members _ _ fun k => by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := (ef D₀ k).mp h
      exact (dom i).mp hi
    · intro h
      obtain ⟨i,_,rfl⟩ := (ef ω k).mp (code.1 k h)
      exact mem.mpr ((dom i).mpr h)
  let ψ : BinarySchema 3 := {
    body := kc_edge_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    freeClosed := kc_edge_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl }
  obtain ⟨R₀,_,hR⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ D₀
  have edge i j (iD : M.mem i D₀) (jD : M.mem j D₀) :
      Rd_entry_d i j R₀ ↔ Kc_edge_d (e f₀) (e g₀) (e b₀) (e i) (e j) := by
    let η := (ρ.push i).push j
    exact (hR i j).trans ((and_iff_right iD).trans ((and_iff_right jD).trans
      ((delta0_image_l e ei ef (kc_edge_delta_l ..) η).trans
        (kc_edge_sat_l W.1 (image_env_l e η) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))))
  have read i j (iD : N.mem i D) (jD : N.mem j D) :
      Rd_entry_d i j (e R₀) ↔ Kc_edge_d (e f₀) (e g₀) (e b₀) i j := by
    obtain ⟨i₀,hi,rfl⟩ := (ef D₀ i).mp (de.symm ▸ iD)
    obtain ⟨j₀,hj,rfl⟩ := (ef D₀ j).mp (de.symm ▸ jD)
    exact (entry i₀ j₀ R₀).symm.trans (edge i₀ j₀ hi hj)
  have graph : Wc_graph_d D (e R₀) F := by
    refine ⟨fun p hp => ?_,fun i a ia => ?_⟩
    · obtain ⟨i,_,a,_,pair⟩ := code.fn_l.1 p hp
      exact ⟨i,a,pair⟩
    · have bound := code.fn_l.bound_l ia
      refine ⟨bound.1,fun j jD _ => (code.fn_l.2.1 j jD).imp fun _ h => h.2,fun y => ?_⟩
      constructor
      · intro ya
        obtain ⟨j,jD,jy⟩ := code.2.2.2.2.2.1 y (code.2.2.2.1 a bound.2 y ya)
        exact ⟨j,jD,(read j i jD bound.1).mpr ((code.edge_l jy ia).mpr ya),jy⟩
      · rintro ⟨j,jD,ji,jy⟩
        exact (code.edge_l jy ia).mp ((read j i jD bound.1).mp ji)
  have well := wf_of_collapse_l W code.fn_l graph
  have well₀ : Wf_rel_d D₀ R₀ := by
    intro A sub ne
    have eA : N.MemberSubset (e A) D := fun y ye => by
      obtain ⟨a,ha,rfl⟩ := (ef A y).mp ye
      exact (dom a).mp (sub a ha)
    obtain ⟨a,aA⟩ := ne
    obtain ⟨y,ye,min⟩ := well (e A) eA ⟨e a,mem.mpr aA⟩
    obtain ⟨s,sA,rfl⟩ := (ef A y).mp ye
    exact ⟨s,sA,fun t tA ts => min (e t) (mem.mpr tA) ((entry t s R₀).mp ts)⟩
  obtain ⟨Y,F₀,fn,collapse,_,_⟩ := wc_collapse_l K (ZF.separates_l Z) well₀
  have zD := (dom z).mpr (code.fn_l.bound_l code.root_l).1
  obtain ⟨a,_,za⟩ := fn.2.1 z zD
  let η : Env M 3 := ⟨fun i => [D₀,R₀,F₀].get i,fun _ => D₀⟩
  have moved : Wc_graph_d (e D₀) (e R₀) (e F₀) :=
    (wc_graph0_sat_l W.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (wc_graph0_delta_l (.bound 0) (.bound 1) (.bound 2)) η).mp
        ((wc_graph0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mpr collapse))
  exact ⟨a,wc_value_unique_l W.1 (ZF.separates_l W) well
    ⟨e F₀,de ▸ moved,(entry z a F₀).mp za⟩ ⟨F,graph,code.root_l⟩⟩

/-- 相同的实数提升为对完整遗传可数层的满覆盖。 -/
theorem kc_hmem_range_l {ω z : M.Domain} (hw : N.IsOmega (e ω)) (zw : M.mem z ω)
    (reals : ∀ b, Fn0_d (e ω) (e ω) b → ∃ a, e a = b) {Ω x : N.Domain}
    (hΩ : N.IsHartogsNumber J Ω (e ω)) (hc : Hmem_d J Ω x) : ∃ a, e a = x := by
  obtain ⟨T,μ,tc,μΩ,⟨f,inj⟩⟩ := hc
  obtain ⟨g,ig⟩ := (hΩ.2 μ (hΩ.1.mem μΩ)).mp μΩ
  obtain ⟨h,ih⟩ := ZF.exists_compositionInjection W J inj ig
  exact kc_cover_range_l Z W e ei ef hw zw reals ⟨tc.1,tc.2.1,fn0_of_function_l L ih.1,
    fun a _ b _ i _ ai bi => ih.2 a b i ai bi⟩

end YesMetaZFC.SetTheory.Pmax
