import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

section _merged_0_RelationHistorySyntax
/-! # 双行迭代史的对象语言规格 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Il_pair_rows_native_d / il_pair_rows_m (B Q G Q' G' A F) in M using I, Z.1 satisfies il_pair_rows_read_l :=
  ⟪esp_function(A) ∧ esp_domain(B, A) ∧ esp_function(F) ∧ esp_domain(B, F) ∧
    (∀ i m f c X R d Y S, esp_entry(i, m, A) → esp_entry(i, f, F) →
      esp_entry(i, c, Q) → esp_entry(i, d, Q') → smdl_sat_l(c, X, R) → smdl_sat_l(d, Y, S) →
      m ∈ Y ∧ Formula.satisfies_isInjectionFromTo_iff(f, X, Y) ∧
      (∀ y, esp_entry(y, m, S) ↔ ∃ x, esp_entry(x, y, f)) ∧
      (∀ x y a b, esp_entry(x, a, f) → esp_entry(y, b, f) → (esp_entry(x, y, R) ↔ esp_entry(a, b, S)))) ∧
    (∀ i j g m n, It_map_d(G', i, j, g) → esp_entry(i, m, A) → esp_entry(j, n, A) → esp_entry(m, n, g)) ∧
    (∀ i j g h f f', It_map_d(G, i, j, g) → It_map_d(G', i, j, h) → esp_entry(i, f, F) → esp_entry(j, f', F) →
      ∀ x y a b, esp_entry(x, y, g) → esp_entry(x, a, f) → esp_entry(a, b, h) → esp_entry(y, b, f'))⟫

/-- 一阶公式完整读取比较图的满像、成员保持与全部交换律。 -/
theorem il_pair_rows_sat_l {n} (ρ : Env M n) (B Q G Q' G' A F : Term n) :
    Formula.satisfies ρ (il_pair_rows_m B Q G Q' G' A F) ↔
      Il_pair_rows_d I (B.eval ρ) (Q.eval ρ) (G.eval ρ) (Q'.eval ρ) (G'.eval ρ) (A.eval ρ) (F.eval ρ) := by
  rw [il_pair_rows_read_l Z]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun h =>
    ⟨h.marker,h.marker_domain,h.factor,h.factor_domain,h.row,h.marker_move,h.commute⟩⟩

set_predicate Il_paired_diagram_d / il_paired_diagram_m (ω α T Q G Q' G' A F) in M using Z satisfies il_paired_diagram_read_l :=
  ⟪it_diagram_sat_l(ω, α, T, Q, G) ∧ it_diagram_sat_l(ω, α, T, Q', G') ∧ il_pair_rows_sat_l(α, Q, G, Q', G', A, F)⟫

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistorySyntax

section _merged_1_RelationHistoryUnion
/-! # 任意序数上的实际双行前缀并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 六张迭代表共享同一个序。每个成员是集合编码的完整前缀。 -/
structure Il_frame_d (I : kpair_convention_l.Interpretation M) (ω α T : M.Domain) (v : Fin 8 → M.Domain) : Prop where
  length : M.MemberSubset (v 0) α
  order : ∀ i j, Rd_entry_d i j (v 1) ↔ Rd_entry_d i j T ∧ M.mem j (v 0)
  small : It_diagram_d I ω (v 0) (v 1) (v 2) (v 3)
  large : It_diagram_d I ω (v 0) (v 1) (v 4) (v 5)
  pair : Il_pair_rows_d I (v 0) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

structure Il_frames_d (I : kpair_convention_l.Interpretation M) (ω α T C : M.Domain) : Prop where
  frame : ∀ r (v : Fin 8 → M.Domain), M.mem r C → Rt_tuple_d v r → Il_frame_d I ω α T v
  cofinal : ∀ i, M.mem i α → ∃ r, ∃ v : Fin 8 → M.Domain, M.mem r C ∧ Rt_tuple_d v r ∧ M.mem i (v 0)
  directed : ∀ r s (v w : Fin 8 → M.Domain), M.mem r C → M.mem s C → Rt_tuple_d v r → Rt_tuple_d w s →
    ∃ t, ∃ q : Fin 8 → M.Domain, M.mem t C ∧ Rt_tuple_d q t ∧
      (∀ a : Fin 6, M.MemberSubset (v (Fin.natAdd 2 a)) (q (Fin.natAdd 2 a))) ∧
      ∀ a : Fin 6, M.MemberSubset (w (Fin.natAdd 2 a)) (q (Fin.natAdd 2 a))

section
variable (a : Fin 6)
set_predicate Il_column_member_d / il_column_member_m[a] (C x) in M :=
  ⟪∃ v : 8, ∃ r ∈ C, rt_tuple_sat_l(v, r) ∧ x ∈ v[⌜Fin.natAdd 2 a⌝ₛ]⟫
end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ι" => Fin.natAdd (m := 6) 2

/-- 条目逐项保留蕴含原表的实际集合包含。 -/
theorem il_table_subset_l {V W : M.Domain} (vf : M.IsSetRelation I V)
    (keep : ∀ i a, Rd_entry_d i a V → Rd_entry_d i a W) : M.MemberSubset V W := by
  intro p hp
  obtain_dep ⟨i,a,ia⟩ := vf p hp
  obtain_dep ⟨q,qa,hq⟩ := keep i a ⟨p,ia,hp⟩
  exact kpair_unique_l M Z.1 qa ia ▸ hq

theorem il_arrow_table_subset_l {α T V W : M.Domain} (order : It_order_d α T)
    (vf : M.IsSetFunction I V) (vd : M.IsDomainOf I T V)
    (keep : ∀ i j a, It_map_d V i j a → It_map_d W i j a) : M.MemberSubset V W :=
  il_table_subset_l Z vf.1 (fun p a pa => by
    obtain_dep ⟨i,j,ij⟩ := order.relation p ((vd p).mpr ⟨a,pa⟩)
    obtain_dep ⟨q,qj,qa⟩ := keep i j a ⟨p,ij,pa⟩
    exact kpair_unique_l M Z.1 qj ij ▸ qa)

/-- 对实际共尾相容前缀集取并。六张表逐项取并，每份前缀在旧指标和旧箭头上精确恢复。 -/
theorem il_frames_union_l {ω α T C : M.Domain} (order : It_order_d α T) (h : Il_frames_d I ω α T C) :
    ∃ U : Fin 6 → M.Domain, It_diagram_d I ω α T (U 0) (U 1) ∧ It_diagram_d I ω α T (U 2) (U 3) ∧
      Il_pair_rows_d I α (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) ∧
      (∀ a x, M.mem x (U a) ↔ Il_column_member_d a C x) ∧
      ∀ r (v : Fin 8 → M.Domain), M.mem r C → Rt_tuple_d v r →
        (∀ a, M.MemberSubset (v (ι a)) (U a)) ∧
        (∀ i x, M.mem i (v 0) →
          (Rd_entry_d i x (U 0) ↔ Rd_entry_d i x (v 2)) ∧ (Rd_entry_d i x (U 2) ↔ Rd_entry_d i x (v 4)) ∧
          (Rd_entry_d i x (U 4) ↔ Rd_entry_d i x (v 6)) ∧ (Rd_entry_d i x (U 5) ↔ Rd_entry_d i x (v 7))) ∧
        ∀ i j f, M.mem j (v 0) →
          (It_map_d (U 1) i j f ↔ It_map_d (v 3) i j f) ∧ (It_map_d (U 3) i j f ↔ It_map_d (v 5) i j f) := by
  obtain_dep ⟨B,bt,hC,_⟩ := ZF.tc_exists_l I Z C
  have collect (a : Fin 6) : ∃ U, ∀ x, M.mem x U ↔ Il_column_member_d a C x := by
    let φ : UnarySchema 1 := {code := closedₛ il_column_member_m a (.bound 1) .newest}
    let ρ : Env M 1 := ⟨fun _ => C,fun _ => C⟩
    obtain_dep ⟨U,us⟩ := ZF.separation_exists_d Z φ ρ B
    have sem x : φ.denote ρ x ↔ Il_column_member_d a C x := readₛ il_column_member_sat_l a (hE := Z.1) ..
    refine ⟨U,fun x => (us x).trans ((and_congr_right fun _ => sem x).trans ⟨And.right,fun q => ⟨?_,q⟩⟩)⟩
    obtain_dep ⟨v,r,hr,code,hx⟩ := q
    exact bt _ (Rt_tuple_d.members_l code bt (bt C hC r hr) (ι a)) x hx
  obtain_dep ⟨U,us⟩ := Classical.axiomOfChoice collect
  have inside {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r) (a : Fin 6) :
      M.MemberSubset (v (ι a)) (U a) := fun x hx => (us a x).mpr ⟨v,r,hr,code,hx⟩
  have entry a i x : Rd_entry_d i x (U a) ↔ ∃ r, ∃ v : Fin 8 → M.Domain,
      M.mem r C ∧ Rt_tuple_d v r ∧ Rd_entry_d i x (v (ι a)) := by
    refine ⟨fun ⟨p,pair,hp⟩ => ?_,fun ⟨r,v,hr,code,p,pair,hp⟩ => ⟨p,pair,inside hr code a p hp⟩⟩
    obtain_dep ⟨v,r,hr,code,hp⟩ := (us a p).mp hp
    exact_pack ⟨r,v,hr,code,p,pair,hp⟩
  have funAt {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r) (a : Fin 6) :
      M.IsSetFunction I (v (ι a)) :=
    let s := h.frame r v hr code
    Fin.cases s.small.model_function (Fin.cases s.small.map_function (Fin.cases s.large.model_function
      (Fin.cases s.large.map_function (Fin.cases s.pair.marker (Fin.cases s.pair.factor (fun i => Fin.elim0 i)))))) a
  have funcs (a : Fin 6) : M.IsSetFunction I (U a) := by
    refine ⟨fun p hp => ?_,fun i x y ix iy => ?_⟩
    · obtain_dep ⟨v,r,hr,code,hp⟩ := (us a p).mp hp
      exact (funAt hr code a).1 p hp
    · obtain_dep ⟨r,v,hr,cr,p,px,hp⟩ := (entry a i x).mp ix
      obtain_dep ⟨s,w,hs,cs,q,qy,hq⟩ := (entry a i y).mp iy
      obtain_dep ⟨t,u,ht,ct,vu,wu⟩ := h.directed r s v w hr hs cr cs
      exact (funAt ht ct a).2 i x y ⟨p,px,vu a p hp⟩ ⟨q,qy,wu a q hq⟩
  have fixed {r v i x} (hr : M.mem r C) (code : Rt_tuple_d v r) (a : Fin 6)
      (total : ∃ y, Rd_entry_d i y (v (ι a))) : Rd_entry_d i x (U a) ↔ Rd_entry_d i x (v (ι a)) := by
    refine ⟨fun ix => ?_,fun ix => (entry a i x).mpr ⟨r,v,hr,code,ix⟩⟩
    obtain_dep ⟨y,iy⟩ := total
    exact (funcs a).2 i y x ((entry a i y).mpr ⟨r,v,hr,code,iy⟩) ix ▸ iy
  have setdom (a : Fin 6) (dom : ∀ r (v : Fin 8 → M.Domain), M.mem r C → Rt_tuple_d v r →
      M.IsDomainOf I (v 0) (v (ι a))) : M.IsDomainOf I α (U a) := by
    intro i
    refine ⟨fun hi => ?_,fun ⟨x,ix⟩ => ?_⟩
    · obtain_dep ⟨r,v,hr,code,hi⟩ := h.cofinal i hi
      obtain_dep ⟨x,ix⟩ := (dom r v hr code i).mp hi
      exact ⟨x,(entry a i x).mpr ⟨r,v,hr,code,ix⟩⟩
    · obtain_dep ⟨r,v,hr,code,ix⟩ := (entry a i x).mp ix
      exact (h.frame r v hr code).length i ((dom r v hr code i).mpr ⟨x,ix⟩)
  have mapdom (a : Fin 6) (dom : ∀ r (v : Fin 8 → M.Domain), M.mem r C → Rt_tuple_d v r →
      M.IsDomainOf I (v 1) (v (ι a))) : M.IsDomainOf I T (U a) := by
    intro p
    refine ⟨fun pt => ?_,fun ⟨f,pf⟩ => ?_⟩
    · obtain_dep ⟨i,j,pair⟩ := order.relation p pt
      obtain_dep ⟨r,v,hr,code,hj⟩ := h.cofinal j (order.bound i j ⟨p,pair,pt⟩).2
      obtain_dep ⟨b,bpair,bv⟩ := ((h.frame r v hr code).order i j).mpr ⟨⟨p,pair,pt⟩,hj⟩
      have pv := kpair_unique_l M Z.1 bpair pair ▸ bv
      obtain_dep ⟨f,pf⟩ := (dom r v hr code p).mp pv
      exact ⟨f,(entry a p f).mpr ⟨r,v,hr,code,pf⟩⟩
    · obtain_dep ⟨r,v,hr,code,pf⟩ := (entry a p f).mp pf
      have pv := (dom r v hr code p).mpr ⟨f,pf⟩
      let s := h.frame r v hr code
      obtain_dep ⟨i,j,pair⟩ := s.small.order.relation p pv
      obtain_dep ⟨b,bpair,bt⟩ := ((s.order i j).mp ⟨p,pair,pv⟩).1
      exact kpair_unique_l M Z.1 bpair pair ▸ bt
  have first {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r)
      {i j : M.Domain} (hj : M.mem j (v 0)) (ij : Rd_entry_d i j T) : M.mem i (v 0) :=
    ((h.frame r v hr code).small.order.bound i j (((h.frame r v hr code).order i j).mpr ⟨ij,hj⟩)).1
  have map_at {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r)
      (a : Fin 6) (gd : M.IsDomainOf I (v 1) (v (ι a))) (ud : M.IsDomainOf I T (U a))
      {i j f : M.Domain} (hj : M.mem j (v 0)) : It_map_d (U a) i j f ↔ It_map_d (v (ι a)) i j f := by
    refine ⟨fun ⟨p,pair,pf⟩ => ?_,fun ⟨p,pair,pf⟩ => ⟨p,pair,(entry a p f).mpr ⟨r,v,hr,code,pf⟩⟩⟩
    obtain_dep ⟨b,bpair,bv⟩ := ((h.frame r v hr code).order i j).mpr ⟨⟨p,pair,(ud p).mpr ⟨f,pf⟩⟩,hj⟩
    exact ⟨p,pair,(fixed hr code a ((gd p).mp (kpair_unique_l M Z.1 bpair pair ▸ bv))).mp pf⟩
  have gbound (a : Fin 6) (dom : M.IsDomainOf I T (U a)) {i j f} (hf : It_map_d (U a) i j f) : Rd_entry_d i j T := by
    obtain_dep ⟨p,pair,pf⟩ := hf
    exact ⟨p,pair,(dom p).mpr ⟨f,pf⟩⟩
  have diagram (a b : Fin 6) (diag : ∀ r (v : Fin 8 → M.Domain), M.mem r C → Rt_tuple_d v r →
      It_diagram_d I ω (v 0) (v 1) (v (ι a)) (v (ι b))) : It_diagram_d I ω α T (U a) (U b) := by
    have qd := setdom a (fun r v hr code => (diag r v hr code).model_domain)
    have gd := mapdom b (fun r v hr code => (diag r v hr code).map_domain)
    have old {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r)
        {i x : M.Domain} (hi : M.mem i (v 0)) : Rd_entry_d i x (U a) ↔ Rd_entry_d i x (v (ι a)) :=
      fixed hr code a (((diag r v hr code).model_domain i).mp hi)
    have maps {r : M.Domain} {v : Fin 8 → M.Domain} (hr : M.mem r C) (code : Rt_tuple_d v r)
        {i j f : M.Domain} (hj : M.mem j (v 0)) : It_map_d (U b) i j f ↔ It_map_d (v (ι b)) i j f :=
      map_at hr code b (diag r v hr code).map_domain gd hj
    refine_pack ⟨order,funcs a,qd,?_,funcs b,gd,?_,?_,?_⟩
    · intro i x ix
      obtain_dep ⟨r,v,hr,code,ix⟩ := (entry a i x).mp ix
      exact (diag r v hr code).models i x ix
    · intro i j f c X R d Y S hf ic jd mx my
      have ij := gbound b gd hf
      obtain_dep ⟨r,v,hr,code,hj⟩ := h.cofinal j (order.bound i j ij).2
      exact (diag r v hr code).elementary i j f c X R d Y S ((maps hr code hj).mp hf)
        ((old hr code (first hr code hj ij)).mp ic) ((old hr code hj).mp jd) mx my
    · intro i f hf x y xy
      obtain_dep ⟨r,v,hr,code,hi⟩ := h.cofinal i (order.bound i i (gbound b gd hf)).2
      exact (diag r v hr code).identity i f ((maps hr code hi).mp hf) x y xy
    · intro i j k f g p hf hg hp x y z xy yz
      have jk := gbound b gd hg
      obtain_dep ⟨r,v,hr,code,hk⟩ := h.cofinal k (order.bound j k jk).2
      exact (diag r v hr code).comp i j k f g p ((maps hr code (first hr code hk jk)).mp hf)
        ((maps hr code hk).mp hg) ((maps hr code hk).mp hp) x y z xy yz
  have sm := diagram 0 1 (fun r v hr code => (h.frame r v hr code).small)
  have lg := diagram 2 3 (fun r v hr code => (h.frame r v hr code).large)
  have ma := setdom 4 (fun r v hr code => (h.frame r v hr code).pair.marker_domain)
  have fa := setdom 5 (fun r v hr code => (h.frame r v hr code).pair.factor_domain)
  have keeps r (v : Fin 8 → M.Domain) (hr : M.mem r C) (code : Rt_tuple_d v r) i x (hi : M.mem i (v 0)) :
      (Rd_entry_d i x (U 0) ↔ Rd_entry_d i x (v 2)) ∧ (Rd_entry_d i x (U 2) ↔ Rd_entry_d i x (v 4)) ∧
      (Rd_entry_d i x (U 4) ↔ Rd_entry_d i x (v 6)) ∧ (Rd_entry_d i x (U 5) ↔ Rd_entry_d i x (v 7)) := by
    let f := h.frame r v hr code
    exact ⟨fixed hr code 0 ((f.small.model_domain i).mp hi),fixed hr code 2 ((f.large.model_domain i).mp hi),
      fixed hr code 4 ((f.pair.marker_domain i).mp hi),fixed hr code 5 ((f.pair.factor_domain i).mp hi)⟩
  have arrows r (v : Fin 8 → M.Domain) (hr : M.mem r C) (code : Rt_tuple_d v r) i j f (hj : M.mem j (v 0)) :
      (It_map_d (U 1) i j f ↔ It_map_d (v 3) i j f) ∧ (It_map_d (U 3) i j f ↔ It_map_d (v 5) i j f) :=
    ⟨map_at hr code 1 (h.frame r v hr code).small.map_domain sm.map_domain hj,
      map_at hr code 3 (h.frame r v hr code).large.map_domain lg.map_domain hj⟩
  have pair : Il_pair_rows_d I α (U 0) (U 1) (U 2) (U 3) (U 4) (U 5) := by
    refine_pack ⟨funcs 4,ma,funcs 5,fa,?_,?_,?_⟩
    · intro i m f c X R d Y S im if₀ ic id mx my
      obtain_dep ⟨r,v,hr,code,hi⟩ := h.cofinal i ((ma i).mpr ⟨m,im⟩)
      have h₀ x := keeps r v hr code i x hi
      exact (h.frame r v hr code).pair.row i m f c X R d Y S ((h₀ m).2.2.1.mp im)
        ((h₀ f).2.2.2.mp if₀) ((h₀ c).1.mp ic) ((h₀ d).2.1.mp id) mx my
    · intro i j g m n hg im jn
      have ij := gbound 3 lg.map_domain hg
      obtain_dep ⟨r,v,hr,code,hj⟩ := h.cofinal j (order.bound i j ij).2
      exact (h.frame r v hr code).pair.marker_move i j g m n ((arrows r v hr code i j g hj).2.mp hg)
        ((keeps r v hr code i m (first hr code hj ij)).2.2.1.mp im) ((keeps r v hr code j n hj).2.2.1.mp jn)
    · intro i j g k f f' hg hk if₀ jf x y a b xy xa ab
      have ij := gbound 1 sm.map_domain hg
      obtain_dep ⟨r,v,hr,code,hj⟩ := h.cofinal j (order.bound i j ij).2
      exact (h.frame r v hr code).pair.commute i j g k f f' ((arrows r v hr code i j g hj).1.mp hg)
        ((arrows r v hr code i j k hj).2.mp hk) ((keeps r v hr code i f (first hr code hj ij)).2.2.2.mp if₀)
        ((keeps r v hr code j f' hj).2.2.2.mp jf) x y a b xy xa ab
  exact_pack ⟨U,sm,lg,pair,us,fun r v hr code => ⟨inside hr code,keeps r v hr code,arrows r v hr code⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryUnion
