import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawGraphSyntax
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationCopyPull
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCopyClass
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 原关系超幂代表的有限对象码

以支撑、所属侧有限幂码、测度码和前驱侧函数码编号实际极限像。
后三项均是原载体中的对象；坐标展开、商投影和标签仍取实际集合图。
固定这些原对象后，其极限像唯一，无须选取商类代表。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

set_predicate Er_count_repr_d / er_count_repr_m (N T Y S k r v E) in M using I :=
  ⟪∃ a d u f b e o D i t y V G p C W g B s,
    eb_pair(v, a, b) ∧ eb_pair(b, d, e) ∧ eb_pair(e, u, f) ∧
    (∀ x, x ∈ D ↔ x ∈ N ∧ esp_entry(x, d, T)) ∧
    Fn0_d(D, N, i) ∧ (∀ x z, esp_entry(x, z, i) ↔ x ∈ D ∧ esp_eq(x, z)) ∧
    er_frame_restrict(t, k, D) ∧ Fn0_d(D, Y, t) ∧ esp_entry(d, y, k) ∧
    (∀ A, A ∈ V ↔ (∃ B ∈ N, esp_entry(B, u, T) ∧
    Rt_trace_d(D, i, T, B, A))) ∧
    Rc_family_d(Y, S, D, y, t, G) ∧
    ep_component_model(D, Y, V, S, o, G, p, C, W) ∧
    g ∈ G ∧ spw_fun(Y, S, y, f) ∧
    Rc_graph_d(Y, S, t, f, g) ∧ esp_entry(g, B, p) ∧
    eb_pair(s, a, B) ∧ esp_entry(s, E, r)⟫

section Unique
variable (ext : Extensional M)
include ext

theoremₛ Er_count_repr_d.unique_l {N T Y S k r v E E' A H}
    (fk : M.IsSetFunction I k) (fr : Fn0_d A H r)
    (h : Er_count_repr_d I N T Y S k r v E) (h' : Er_count_repr_d I N T Y S k r v E') : E = E' := by
  have entry {x y q} (h : Rd_entry_d x y q) : M.PairMember I x y q := by
    haveₛ⟨p, pair, hp⟩ := h
    let ρ := envₛ[p, x, y]
    exact ⟨p, by
      balance [Iff.mp, I.satisfies_code_iff, ((kpair_sat_l M ext ρ .newest (.bound 1) (.bound 2)).mpr pair)] , hp⟩
  haveₛ⟨a, d, u, f, b, e, o, D, i, t, y, V, G, p, C, W, g, B, s,
    va, bd, eu, dc, fi, id, rt, ft, kdy, measure, family, model, hg, _, graph, gp, sa, sr⟩ := h
  haveₛ⟨a', d', u', f', b', e', o', D', i', t', y', V', G', p', C', W', g', B', s',
    va', bd', eu', dc', fi', id', rt', _, kdy', measure', family', model', hg', _, graph', gp', sa', sr'⟩ := h'
  haveₛ⟨ea, eb⟩ := kpair_injective_l M va' va
  subst a' b'
  haveₛ⟨ed, ee⟩ := kpair_injective_l M bd' bd
  subst d' e'
  haveₛ⟨eu, ef⟩ := kpair_injective_l M eu' eu
  subst u' f'
  have eq := ext.eq_of_same_members D' D (fun x => (dc' x).trans (dc x).symm)
  subst D'
  have eq := fi'.ext_l ext fi (fun x hx =>
    ⟨x, (id' x x).mpr ⟨hx, rfl⟩, (id x x).mpr ⟨hx, rfl⟩⟩)
  subst i'
  have eq := rt'.1.eq_of_pairMember_iff ext rt.1 (fun x z => (rt'.2 x z).trans (rt.2 x z).symm)
  subst t'
  have eq := fk.2 d y' y (entry kdy') (entry kdy)
  subst y'
  have eq := ext.eq_of_same_members V' V (fun B => (measure' B).trans (measure B).symm)
  subst V'
  have eq := ext.eq_of_same_members G' G (fun g => (family' g).trans (family g).symm)
  subst G'
  chaseₛ [model'.map, model.map] as eq : p' = p
  subst p'
  haveₛ eq := graph'.unique_l via [((family g').mp hg').1, ((family g).mp hg).1]
  subst g'
  have eq := model.map.projection.1.2 g B' B (entry gp') (entry gp)
  subst B'
  have sr' : Rd_entry_d s E' r := kpair_unique_l M ext sa' sa ▸ sr'
  balance [fr.2.2, (fr.bound_l sr).1, (fr.bound_l sr).2, (fr.bound_l sr').2]

end Unique
end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原关系模型的实际扩张子极限保持无限基数界

全部支撑及三个原对象组成有限次积。分离出合法代表码后，唯一像关系
形成一个满射到原直接极限的集合函数；取最小序数编号给出计数界。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ er_size_l {ω μ L N T κ ℓ F z Γ Y S k J O Z A p V W r H R}
    (hω : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (cn : M.CardinalLessOrEqual I N μ) (cy : M.CardinalLessOrEqual I Y μ)
    (cl : M.CardinalLessOrEqual I L μ) (fk : M.IsSetFunctionFromTo I k Γ Y)
    (down : ∀ d x, M.mem d Γ → M.mem x N → Rd_entry_d x d T → M.mem x Γ)
    (h : Er_graph_d I ω L N T κ ℓ F z Y S k J O Z A p V W)
    (limit : Di_limit_d A p V W r H R) : M.CardinalLessOrEqual I H μ := by
  have small {B D} (sub : M.MemberSubset B D) (cd : M.CardinalLessOrEqual I D μ) :
      M.CardinalLessOrEqual I B μ := by
    obtainₛ f, hf := ⟪B ↪ D⟫ using I
    balance [ZF.exists_compositionInjection] via [cd]
  haveₛ⟨P,ps⟩ := ZF.fseq_space_exists_l I hZF hω L
  have cp := ZF.fseq_bound_l I hZF hω inf cl ps
  have cj : M.CardinalLessOrEqual I J μ := small (fun a ha => by
    haveₛ⟨n, hn, fa, _⟩ := (h.indices a).mp ha
    exact (ps a).mpr ⟨n, hn, by balance [fn0_function_l]⟩) cp
  obtainₛ H₂, prod₂ := ⟪N × Y⟫ using I
  obtainₛ H₁, prod₁ := ⟪N × H₂⟫ using I
  obtainₛ H₀, prod₀ := ⟪J × H₁⟫ using I
  have ch := ZF.infinite_product_l I hZF hω inf cj
    (ZF.infinite_product_l I hZF hω inf cn (ZF.infinite_product_l I hZF hω inf cn cy prod₂) prod₁) prod₀
  let I₀ := I
  obtainₛ B, legal := ⟪v ∈ H₀ | ∃ E, Er_count_repr_d(N, T, Y, S, k, r, v, E)⟫
  have bound {v E} (he : Er_count_repr_d I N T Y S k r v E) : M.mem E H := by
    haveₛ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, image⟩ := he
    exact (limit.projection.bound_l image).2
  obtainₛ f, ff, fs := ⟪v ∈ B ↦ E ∈ H | Er_count_repr_d(N, T, Y, S, k, r, v, E)⟫ using I₀
  case unique => exact fun v _ E E' he he' => he.unique_l I hZF.1 fk.1 limit.projection he'
  have onto E (he : M.mem E H) : ∃ v, M.mem v B ∧ Rd_entry_d v E f := by
    haveₛ⟨s, hsE⟩ := (limit.range E).mp he
    have hs := (limit.projection.bound_l hsE).1
    haveₛ⟨a, B₀, pair, atB⟩ := (h.nodes s).mp hs
    have ha := (h.projection.bound_l ((h.index s a B₀ pair).mpr hs)).2
    haveₛ⟨o, C, Q, hao, co, hB⟩ := atB
    haveₛ⟨n, m, b, d, u, D, i, t, y, U, G, q, C', Q',
      _, _, _, _, _, space, value, dc, fi, id, rt, kdy, measure, family, model⟩ := h.components a o hao
    haveₛ⟨ec, eq⟩ := kpair_injective_l M model.code.1 co
    subst C' Q'
    haveₛ⟨g, hgq⟩ := (model.map.range B₀).mp hB
    chaseₛ [model.map.projection] as hg : M.mem g G
    haveₛ⟨_, b, fb, gb⟩ := (family g).mp hg
    have hd := space.elim fun v _ => v 0
    have hu := (value.bounds_l I).2.1
    chaseₛ as dΓ : M.mem d Γ
    have ft := fn0_of_function_l (ZF.modelsKP hZF) (rt.isSetFunctionFromTo fk
      (fun x hx => down d x dΓ ((dc x).mp hx).1 ((dc x).mp hx).2))
    haveₛ⟨e, pe⟩ := (I).total u b
    obtain ⟨v₁, p₁⟩ := (I).total d e
    haveₛ⟨v, pv⟩ := (I).total a v₁
    have actual : Er_count_repr_d I N T Y S k r v E :=
      ⟨a, d, u, b, v₁, e, o, D, i, t, y, U, G, q, C, Q, g, B₀, s,
        pv, p₁, pe, dc, fi, id, rt, ft, kdy, measure, family, model, hg, fb, gb, hgq, pair, hsE⟩
    have hvH := (prod₀ v).mpr ⟨a, ha, v₁, (prod₁ v₁).mpr
      ⟨d, hd, e, (prod₂ e).mpr ⟨u, hu, b, fb.mem_l I, pe⟩, p₁⟩, pv⟩
    have hv := (legal v).mpr ⟨hvH, E, actual⟩
    exact ⟨v, hv, (fs v E).mpr ⟨hv, actual⟩⟩
  exact ZF.ordinal_image_bound_l I hZF inf.1.1
    (small (fun v hv => ((legal v).mp hv).1) ch) ff onto

theoremₛ er_countable_l {ω L N T κ ℓ F z Γ Y S k J O Z A p V W r H R}
    (hω : M.IsOmega ω) (cn : M.CardinalLessOrEqual I N ω) (cy : M.CardinalLessOrEqual I Y ω)
    (cl : M.CardinalLessOrEqual I L ω) (fk : M.IsSetFunctionFromTo I k Γ Y)
    (down : ∀ d x, M.mem d Γ → M.mem x N → Rd_entry_d x d T → M.mem x Γ)
    (h : Er_graph_d I ω L N T κ ℓ F z Y S k J O Z A p V W)
    (limit : Di_limit_d A p V W r H R) : M.CardinalLessOrEqual I H ω := by
  exact er_size_l hZF hω ⟨ZF.omega_cardinal_l I hZF hω,ZF.exists_inclusionInjection hZF I (fun _ u => u)⟩
    cn cy cl fk down h limit

/-- 活动边的支撑取所属载体中的真实对象码，计数只依赖两侧载体的计数。 -/
theoremₛ It_active_d.size_l {ω μ c X R d Y S b j p H U}
    (hω) (inf : M.IsInfiniteCardinal I ω μ) (cn : M.CardinalLessOrEqual I X μ) (cy : slotTypeₛ(cy from er_size_l))
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (target : Smdl_d I b H U)
    (edge : It_active_d hZF ω c d b j p) : M.CardinalLessOrEqual I H μ := by
  haveₛ⟨κ, ℓ, F, X', R', Y', S', _, mx', my', w, z, Γ, k, L, J, O, Z, A, q, V, W, r, H', U',
    _, _, agree, length, graph, _, limit, target', _, _⟩ := edge
  haveₛ⟨ex, er⟩ := smdl_unique_l I mx' mx
  subst X' R'
  haveₛ⟨ey, es⟩ := smdl_unique_l I my' my
  subst Y' S'
  haveₛ⟨eh, eu⟩ := smdl_unique_l I target' target
  subst H' U'
  obtainₛ i, fi := ⟪L ↪ X⟫ using I via (fun x hx => ((length x).mp hx).1)
  haveₛ⟨s, fs⟩ := cn
  exact er_size_l hZF hω inf ⟨s, fs⟩ cy (ZF.exists_compositionInjection hZF I fi fs)
    agree.injection.1 agree.downward graph limit

theoremₛ It_active_d.countable_l {ω c X R d Y S b j p H U}
    (hω) (cn : M.CardinalLessOrEqual I X ω) (cy : slotTypeₛ(cy from er_countable_l))
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) (target : Smdl_d I b H U)
    (edge : It_active_d hZF ω c d b j p) : M.CardinalLessOrEqual I H ω := by
  exact edge.size_l hZF hω ⟨ZF.omega_cardinal_l I hZF hω,ZF.exists_inclusionInjection hZF I (fun _ u => u)⟩
    cn cy mx my target

end YesMetaZFC.SetTheory.LargeCardinal
