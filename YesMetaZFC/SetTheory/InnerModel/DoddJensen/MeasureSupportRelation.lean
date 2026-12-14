import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportEdge

/-! # 把临界点上的二元关系提升到外部代表函数
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_edge_test_d / dj_edge_test_m (κ l n m q r P D F J E t) in M using e :=
  ⟪∃ s ∈ P, ∃ v ∈ D, ∃ x ∈ κ, ∃ y ∈ κ, Cp0_d(n,l,κ,q,t,s) ∧ Cp0_d(m,l,κ,r,t,v) ∧
    rd_entry0_sat_l(s,x,F) ∧ rd_entry0_sat_l(v,y,J) ∧ rd_entry0_sat_l(x,y,E)⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o c R j b Y W d S f : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S)
  (oj : It_map_d G o j f)
include h hw zero so sj oj

/-- 两个外部函数不必属于原层。只要逐值隶属关系在原层，就能把目标的一条边
拉回到原测度中的同一个齐性集合上。 -/
theoremₛ relation_edge_l {A E E' m n P D F J F' J' s v ξ η g h' B T t u}
    (sample : Nm_sample_d I ω κ U) (hn : M.mem n ω) (hm : M.mem m ω)
    (sp : M.IsFunctionSpace I P n κ) (sd : M.IsFunctionSpace I D m κ)
    (px : M.mem P X) (dx : M.mem D X) (ff : Fn0_d P κ F) (fj : Fn0_d D κ J)
    (ff' : Rd_entry_d F F' f) (jj' : Rd_entry_d J J' f)
    (ss : Dj_seeds_d Z K j b n s) (vv : Dj_seeds_d Z K j b m v)
    (sx : Rd_entry_d s ξ F') (vy : Rd_entry_d v η J') (ee : Rd_entry_d E E' f) (xy : Rd_entry_d ξ η E')
    (fg : Fn0_d κ A g) (fh : Fn0_d κ A h')
    (color : ∀ i a w z, Rd_entry_d i w g → Rd_entry_d a z h' → Rd_entry_d i a E → M.mem w z)
    (comp : Cp0_d P κ A F g B) (comp' : Cp0_d D κ A J h' T)
    (ts : KPair_d M t B s) (uv : KPair_d M u T v) :
    ∃ H, M.mem H U ∧ Nm_edge_d Z H t u := by
  have st := (h.stages o κ X U c R so).1
  have dst := (h.stages j b Y W d S sj).1
  have fn := h.arrow_function_l oj so sj
  obtain_dep ⟨l, e, q, r, hl, seeds, fq, fr, cs, cv, cover⟩ := ss.merge_l Z hw dst.ordinal hn hm vv
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  obtain_dep ⟨D', _, dd⟩ := fn.2.2 D dx
  have fixed a (ha : M.mem a ω) := h.fixed_l Z oj so.1 (hw.subset_limitOrdinal k st.limit_l a ha)
  have sub := st.ordinal.transitive l (hw.subset_limitOrdinal k st.limit_l l hl)
  have qq := h.fixed_tuple_l Z oj so sj hw hn (fq.mono_target_l sub)
  have rr := h.fixed_tuple_l Z oj so sj hw hm (fr.mono_target_l sub)
  have kb := h.critical o j f κ b oj so.1 sj.1
  let ρ (a P D F J E : M.Domain) : Env M 11 := ⟨fun i => [a,l,n,m,q,r,P,D,F,J,E].get i, fun _ => a⟩
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ dj_edge_test_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (cp0_delta_l ..) (.conj (cp0_delta_l ..) (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))) }
  have read a P D F J E w : φ.denote (ρ a P D F J E) w ↔ Dj_edge_test_d a l n m q r P D F J E w :=
    readₛ dj_edge_test_sat_l Z.1 ..
  have params : ∀ i, Rd_entry_d ((ρ κ P D F J E).bound i) ((ρ b P' D' F' J' E').bound i) f :=
    Fin.cases kb (Fin.cases (fixed l hl) (Fin.cases (fixed n hn) (Fin.cases (fixed m hm)
      (Fin.cases qq (Fin.cases rr (Fin.cases pp (Fin.cases dd (Fin.cases ff' (Fin.cases jj'
        (Fin.cases ee (fun i => i.elim0)))))))))))
  have ps := (h.tuple_space_l Z oj so sj hw hn sp pp s).mpr (fn0_function_l k ss.1)
  have dv := (h.tuple_space_l Z oj so sj hw hm sd dd v).mpr (fn0_function_l k vv.1)
  have xb := ((h.fn_image_l Z oj so sj pp kb ff').mp ff).bound_l sx
  have yb := ((h.fn_image_l Z oj so sj dd kb jj').mp fj).bound_l vy
  obtain_dep ⟨H, hu, pos⟩ := h.measure_test_l C hw sample zero so sj oj hl φ _ _ params
    (.inl ⟨e, seeds, fun _ => (read b P' D' F' J' E' e).mpr
      ⟨s, ps, v, dv, ξ, xb.2, η, yb.2, cs, cv, sx, vy, xy⟩⟩)
  refine ⟨H, hu, dj_merge_eval_l Z st.ordinal (st.ultra.base.bounds H hu) sp sd comp.1 comp'.1 ts uv
    seeds.1 seeds.2.1 fq fr cs cv cover ?_⟩
  intro w fw iw
  obtain_dep ⟨w₁, _, w₂, _, i, ik, a, ak, cq, cr, wi, wa, ia⟩ :=
    (read κ P D F J E w).mp (pos w fw iw)
  obtain_dep ⟨x, _, ix⟩ := fg.2.1 i ik
  obtain_dep ⟨y, _, ay⟩ := fh.2.1 a ak
  exact ⟨w₁, w₂, x, y, cq, cr, (comp.value_l ff fg wi).mpr ix, (comp'.value_l fj fh wa).mpr ay,
    color i a x y ix ay ia⟩

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
