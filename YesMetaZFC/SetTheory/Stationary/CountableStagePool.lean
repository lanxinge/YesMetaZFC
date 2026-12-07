import YesMetaZFC.SetTheory.Stationary.CountableStageSubsets
import YesMetaZFC.SetTheory.Stationary.CountableRawLimit

/-! # 上方扩张中的低塔子集统一值域 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 同一旧集合的子集在某个真实低塔扩张中具有逐成员相等的副本。 -/
noncomputable def Ct_subset_at_d (z : M.Models ZF) (e : M.Domain → E.Domain) (G : M.Domain → Prop)
    {ω η : M.Domain} (s : Cr_stage_m z ω η) (B : M.Domain) (x : E.Domain) : Prop :=
  let g := fun p => M.mem p s.conditions ∧ G p
  let V := extension_l M z s.conditions s.relation s.conditions g
  E.MemberSubset x (e B) ∧ ∃ j : M.Domain → V.Domain, ∃ y : V.Domain,
    (∀ d, Gval_d M s.conditions s.relation s.conditions g d (j d)) ∧
    V.MemberSubset y (j B) ∧ ∀ d, E.mem (e d) x ↔ V.mem (j d) y

/-- 值域的接受测试只读取地面索引、载体列和接受表。 -/
noncomputable def Ct_pool_d (w C T F B H x : E.Domain) : Prop :=
  E.MemberSubset x B ∧ ∃ i, E.mem i w ∧ ∃ Q, E.mem Q C ∧ Rd_entry_d i Q T ∧
    ∃ D, E.mem D F ∧ ∀ d, E.mem d B → (E.mem d x ↔ ∃ p, E.mem p H ∧ E.mem p Q ∧ Rd_entry_d d p D)

private set_predicate ct_pool_native_d / ct_pool_m (w C T F B H x) in M satisfies ct_pool_native_sat_l :=
  ⟪(∀ d ∈ x, d ∈ B) ∧ (∃ i ∈ w, ∃ Q ∈ C,
    rd_entry0_sat_l(i, Q, T) ∧ (∃ D ∈ F,
    ∀ d ∈ B, d ∈ x ↔ (∃ p ∈ H, p ∈ Q ∧ rd_entry0_sat_l(d, p, D))))⟫

private theorem ct_pool_sat_l (z : Extensional E) {n} (σ : Env E n) (w C T F B H x : Term n) :
    Formula.satisfies σ (ct_pool_m w C T F B H x) ↔
      Ct_pool_d (w.eval σ) (C.eval σ) (T.eval σ) (F.eval σ) (B.eval σ) (H.eval σ) (x.eval σ) := by
  simp only [ct_pool_m,Ct_pool_d,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    rd_entry0_sat_l z,Definitional.Term.eval_weaken]
  rfl

private theorem ct_pool_choose_l (z : E.Models ZF) (w C T F B H : E.Domain) :
    ∃ Y, ∀ x, E.mem x Y ↔ Ct_pool_d w C T F B H x := by
  obtain_dep ⟨X,pow⟩ := ZF.exists_powerSet z B
  let φ : UnarySchema 6 := { code := closedₛ ct_pool_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest }
  let σ : Env E 6 := ⟨fun i => [w,C,T,F,B,H].get i,fun _ => B⟩
  obtain_dep ⟨Y,law⟩ := ZF.separation_exists_d z φ σ X
  have sat x : φ.denote σ x ↔ Ct_pool_d w C T F B H x := readₛ ct_pool_sat_l z.1 ..
  exact ⟨Y,fun x => (law x).trans ⟨fun h => (sat x).mp h.2,fun h => ⟨(pow x).mpr h.1,(sat x).mpr h⟩⟩⟩
variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}

/-- 接受表与实际低塔子集逐项双向对应。 -/
theorem cr_subset_table_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H : E.Domain} (readH : ∀ x, E.mem x H ↔ ∃ p, M.mem p K ∧ G p ∧ e p = x)
    {B C T P₀ F : M.Domain} (powK : M.IsPowerSetOf C K) (tt : M.IsSetFunctionFromTo I T ω C)
    (readT : ∀ i Q, Rd_entry_d i Q T ↔ ∃ δ V, Rd_entry_d i δ η ∧ V_d I δ V ∧ Ct_carrier_d I ω V Q)
    (prod : M.IsCartesianProduct I P₀ B K) (powF : M.IsPowerSetOf F P₀) :
    ∀ x, Ct_pool_d (e ω) (e C) (e T) (e F) (e B) H x ↔
      ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B x := by
  have readValue (Q₀ F₀ d : M.Domain) (sub : M.MemberSubset Q₀ K) :
      (∃ p, E.mem p H ∧ E.mem p (e Q₀) ∧ Rd_entry_d (e d) p (e F₀)) ↔
        ∃ p, (M.mem p Q₀ ∧ G p) ∧ Rd_entry_d d p F₀ := by
    have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1
    constructor
    · rintro ⟨p,hp,hQ,edge⟩
      obtain_dep ⟨q,_,hq,rfl⟩ := (readH p).mp hp
      exact ⟨q,⟨(image_member_l e inj full).mp hQ,hq⟩,(entry d q F₀).mpr edge⟩
    · rintro ⟨p,⟨hp,hG⟩,edge⟩
      exact ⟨e p,(readH _).mpr ⟨p,sub p hp,hG,rfl⟩,(image_member_l e inj full).mpr hp,(entry d p F₀).mp edge⟩
  have tableAt (s : Cr_stage_m Z ω η) : Rd_entry_d s.index s.conditions T :=
    (readT _ _).mpr ⟨s.height,s.set,s.edge,s.rank,s.carrier⟩
  have tables (s : Cr_stage_m Z ω η) :=
    ct_subset_tables_l Z prod ((powK _).mp (tt.output_mem_of_pairMember (tableAt s)))
      (ct_order_l Z s.carrier s.order) (h.low_generic_l hZFC s)
  intro x
  constructor
  · rintro ⟨hx,code⟩
    obtain_dep ⟨i,hi,Q,_,edge,D,hD,tab⟩ := code
    obtain ⟨i₀,hi₀,rfl⟩ := (full ω i).mp hi
    obtain_dep ⟨i,Q₀,ie,ii,rfl⟩ := (image_entries_l e full tt.1.1 (e i₀) Q).mp edge
    obtain rfl := inj ii
    obtain ⟨F₀,_,rfl⟩ := (full F D).mp hD
    obtain_dep ⟨s,hs⟩ := h.stage_l hZFC i hi₀
    have sq := tt.1.2 i s.conditions Q₀ (hs ▸ tableAt s) ie
    subst Q₀
    let g := h.low_generic_l hZFC s
    let O := ct_order_l Z s.carrier s.order
    obtain_dep ⟨p,hp⟩ := g.inhabited
    obtain_dep ⟨j,checks,ff,_⟩ := check_map_l O Z g hp
    have ground d := (gval_check_map_l O Z g hp j checks d (j d)).mpr rfl
    obtain_dep ⟨y,sub,read⟩ := (tables s j ground).2 F₀
    have sK := (powK _).mp (tt.output_mem_of_pairMember (tableAt s))
    refine_pack ⟨s,hx,j,y,ground,sub,fun d => ⟨?_,?_⟩⟩
    · intro dx
      have hd := (image_member_l e inj full).mp (hx (e d) dx)
      exact (read d).mpr ⟨hd,(readValue _ _ d sK).mp ((tab _ ((image_member_l e inj full).mpr hd)).mp dx)⟩
    · intro dy
      obtain_dep ⟨hd,accept⟩ := (read d).mp dy
      exact (tab _ ((image_member_l e inj full).mpr hd)).mpr ((readValue _ _ d sK).mpr accept)
  · rintro ⟨s,sub,j,y,ground,subY,readY⟩
    obtain_dep ⟨F₀,hF,read⟩ := (tables s j ground).1 y subY
    have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1
    refine_pack ⟨sub,e s.index,(image_member_l e inj full).mpr (h.heights.input_mem_of_pairMember s.edge),
        e s.conditions,(image_member_l e inj full).mpr (tt.output_mem_of_pairMember (tableAt s)),(entry _ _ _).mp (tableAt s),e F₀,(image_member_l e inj full).mpr ((powF _).mpr hF),?_⟩
    intro d hd
    obtain ⟨d₀,hd₀,rfl⟩ := (full B d).mp hd
    exact (readY d₀).trans ((read d₀).trans ((and_iff_right hd₀).trans (readValue _ _ d₀ ((powK _).mp (tt.output_mem_of_pairMember (tableAt s)))).symm))

/-- 单一旧幂集提供全部低塔的名字界，用实际原泛型逐表求值。 -/
theorem cr_subset_pool_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H : E.Domain} (readH : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x) (B : M.Domain) :
    ∃ Y, ∀ x, E.mem x Y ↔ ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B x := by
  obtain_dep ⟨D,T,powK,tt,readT⟩ := ct_family_exists_l I Z h.heights h.boundRank h.bound
  obtain ⟨P₀,prod⟩ := ZF.exists_cartesianProduct Z I B K
  obtain_dep ⟨F,powF⟩ := ZF.exists_powerSet Z P₀
  obtain ⟨H₀,inter⟩ := KP.intersection_exists_d (ZF.modelsKP z) H (e K)
  have hit x : E.mem x H₀ ↔ ∃ p, M.mem p K ∧ G p ∧ e p = x := by
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := (readH x).mp ((inter x).mp hx).1
      exact ⟨p,(image_member_l e inj full).mp ((inter _).mp hx).2,hp,rfl⟩
    · rintro ⟨p,pK,hp,rfl⟩
      exact (inter _).mpr ⟨(readH _).mpr ⟨p,hp,rfl⟩,(image_member_l e inj full).mpr pK⟩
  obtain_dep ⟨Y,read⟩ := ct_pool_choose_l z (e ω) (e D) (e T) (e F) (e B) H₀
  exact ⟨Y,fun x => (read x).trans (cr_subset_table_l hZFC h z e inj full hit powK tt readT prod powF x)⟩

/-- 用 O11 的受限迹在 P 内形成同一低塔子集池。 -/
theorem cr_subset_pool_in_p_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B : M.Domain} (wW : M.mem ω W) (bW : M.mem B W) (lim : M.IsLimitOrdinal m)
    {V : E.Domain} (tr : E.TransitiveSet V) (fixed : E.MemberSubset (e W) V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H V ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x) :
    ∃ Y, E.mem Y V ∧ ∀ x, E.mem x Y ↔ ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B x := by
  let S := rt_model_l V nv
  let v : S.Domain → E.Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf (a : S.Domain) x : E.mem x (v a) ↔ ∃ b, S.mem b a ∧ v b = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  have ev := image_entry_iff_l v vi vf (KP.exists_pair (ZF.modelsKP zV)) z.1
  let put (a : M.Domain) (ha : M.mem a W) : S.Domain := ⟨e a,fixed _ ((image_member_l e ei ef).mpr ha)⟩
  obtain_dep ⟨C,T,powK,tt,readT⟩ := ct_family_exists_l I Z h.heights h.boundRank h.bound
  obtain ⟨P₀,prod⟩ := ZF.exists_cartesianProduct Z I B K
  obtain_dep ⟨F,powF⟩ := ZF.exists_powerSet Z P₀
  have kW := ZF.v_mem_l I Z h.boundRank h.rank h.below
  have cW := v_power_mem_l I h.rank lim kW powK
  have fW := v_power_mem_l I h.rank lim (ZF.v_product_mem_l I Z h.rank lim bW kW prod) powF
  obtain_dep ⟨A,prodT⟩ := ZF.exists_cartesianProduct Z I ω C
  have tW := v_subset_mem_l I h.rank (ZF.v_product_mem_l I Z h.rank lim wW cW prodT)
    (fun a ha => by
      obtain_dep ⟨i,Q,pair⟩ := tt.1.1 a ha
      exact (prodT a).mpr ⟨i,tt.input_mem_of_pairMember ⟨a,pair,ha⟩,Q,tt.output_mem_of_pairMember ⟨a,pair,ha⟩,pair⟩)
  obtain_dep ⟨H,hV,hit⟩ := trace K kW
  let w := put ω wW
  let b := put B bW
  let c := put C cW
  let t := put T tW
  let f := put F fW
  let H₀ : S.Domain := ⟨H,hV⟩
  obtain_dep ⟨Y,read⟩ := ct_pool_choose_l zV w c t f b H₀
  have lookup (d Q D : S.Domain) : (∃ p, S.mem p H₀ ∧ S.mem p Q ∧ Rd_entry_d d p D) ↔
      ∃ p, E.mem p H ∧ E.mem p (v Q) ∧ Rd_entry_d (v d) p (v D) := by
    constructor
    · rintro ⟨p,ph,pq,dp⟩
      exact ⟨v p,ph,pq,(ev d p D).mp dp⟩
    · rintro ⟨p,ph,pq,dp⟩
      let p₀ : S.Domain := ⟨p,tr H hV p ph⟩
      exact ⟨p₀,ph,pq,(ev d p₀ D).mpr dp⟩
  have law x : E.mem x (v Y) ↔ Ct_pool_d (e ω) (e C) (e T) (e F) (e B) H x := by
    constructor
    · intro hx
      let x₀ : S.Domain := ⟨x,tr Y.val Y.property x hx⟩
      obtain_dep ⟨sub,i,iw,Q,Qc,iq,D,Df,readX⟩ := (read x₀).mp hx
      refine_pack ⟨fun d hd => sub ⟨d,tr x x₀.property d hd⟩ hd,v i,iw,v Q,Qc,(ev i Q t).mp iq,v D,Df,?_⟩
      intro d hd
      let d₀ : S.Domain := ⟨d,tr (e B) b.property d hd⟩
      exact (readX d₀ hd).trans (lookup d₀ Q D)
    · rintro ⟨sub,i,iw,Q,Qc,iq,D,Df,readX⟩
      let i₀ : S.Domain := ⟨i,tr (e ω) w.property i iw⟩
      let Q₀ : S.Domain := ⟨Q,tr (e C) c.property Q Qc⟩
      let D₀ : S.Domain := ⟨D,tr (e F) f.property D Df⟩
      let φ : UnarySchema 3 := {
        code := closedₛ Formula.existsMem (.bound 1) (.conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4))) }
      let σ : Env S 3 := ⟨fun i => [H₀,Q₀,D₀].get i,fun _ => H₀⟩
      have sat d : φ.denote σ d ↔ ∃ p, S.mem p H₀ ∧ S.mem p Q₀ ∧ Rd_entry_d d p D₀ := by
        simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
          Formula.satisfies_mem_iff,rd_entry0_sat_l zV.1]
        rfl
      obtain ⟨x₀,sep⟩ := ZF.separation_exists_d zV φ σ b
      have value d := (sep d).trans (and_congr_right fun _ => (sat d).trans (lookup d Q₀ D₀))
      have same : v x₀ = x := z.1.eq_of_same_members _ _ fun d => by
        constructor
        · intro hd
          let d₀ : S.Domain := ⟨d,tr x₀.val x₀.property d hd⟩
          obtain_dep ⟨db,test⟩ := (value d₀).mp hd
          exact (readX d db).mpr test
        · intro hd
          let d₀ : S.Domain := ⟨d,tr (e B) b.property d (sub d hd)⟩
          exact (value d₀).mpr ⟨sub d hd,(readX d (sub d hd)).mp hd⟩
      have hx : S.mem x₀ Y := (read x₀).mpr ⟨fun d hd => ((value d).mp hd).1,i₀,iw,Q₀,Qc,(ev i₀ Q₀ t).mpr iq,
        D₀,Df,fun d hd => (sep d).trans ((and_iff_right hd).trans (sat d))⟩
      exact same ▸ hx
  exact ⟨v Y,Y.property,fun x => (law x).trans (cr_subset_table_l hZFC h z e ei ef hit powK tt readT prod powF x)⟩

/-- 原低塔子集的接受表在更高的实际低塔中解释出逐成员相同的集合。 -/
theorem Ct_subset_at_d.raise_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    {e : M.Domain → E.Domain} {s t : Cr_stage_m Z ω η} {B : M.Domain} {x : E.Domain}
    (hx : Ct_subset_at_d Z e G s B x) (st : M.mem s.height t.height) :
    Ct_subset_at_d Z e G t B x := by
  obtain_dep ⟨sub,j,y,gnd,ys,read⟩ := hx
  have qs : M.MemberSubset s.conditions t.conditions := by
    intro q hq
    obtain_dep ⟨⟨qV,cond⟩,small⟩ := (s.carrier q).mp hq
    exact (t.carrier q).mpr ⟨⟨ZF.v_mono_l I Z s.rank t.rank
      ((v_ordinal_l I t.rank).transitive s.height st) q qV,cond⟩,small⟩
  let os := ct_order_l Z s.carrier s.order
  let ot := ct_order_l Z t.carrier t.order
  let gs := h.low_generic_l hZFC s
  let gt := h.low_generic_l hZFC t
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I B s.conditions
  obtain_dep ⟨F,hF,old⟩ := (ct_subset_tables_l Z prod (fun _ h => h) os gs j gnd).1 y ys
  obtain_dep ⟨C,pr⟩ := ZF.exists_cartesianProduct Z I B t.conditions
  obtain_dep ⟨b,hb⟩ := gt.inhabited
  obtain_dep ⟨k,checks,_,_⟩ := check_map_l ot Z gt hb
  have base d := (gval_check_map_l ot Z gt hb k checks d (k d)).mpr rfl
  obtain_dep ⟨z,hz,new⟩ := (ct_subset_tables_l Z pr (fun _ h => h) ot gt k base).2 F
  refine_pack ⟨sub,k,z,base,hz,fun d => (read d).trans ((old d).trans ((and_congr_right fun _ => ?_).trans (new d).symm))⟩
  constructor
  · rintro ⟨p,⟨hp,gp⟩,dp⟩
    exact ⟨p,⟨qs p hp,gp⟩,dp⟩
  · rintro ⟨p,⟨_,gp⟩,⟨v,pair,hv⟩⟩
    obtain_dep ⟨a,_,q,hq,pair'⟩ := (prod v).mp (hF v hv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨q,⟨hq,gp⟩,v,pair,hv⟩

end YesMetaZFC.SetTheory.Stationary
