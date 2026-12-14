import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportTest
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrder

/-! # 共同支撑上的隶属比较

将两列临界点递增合并。两张投影只有有限序数坐标，因而在全程固定。
原层的有界比较式在共同支撑上通过种子检验后，任何落在所得测度一集内的
递增赋值都会保持该条隶属边。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Dj_color_d / dj_color_m (κ l n m q r P D F G A B t) in M :=
  ⟪∃ s ∈ P, ∃ v ∈ D, ∃ x ∈ A, ∃ y ∈ B,
    Cp0_d(n,l,κ,q,t,s) ∧ Cp0_d(m,l,κ,r,t,v) ∧
    rd_entry0_sat_l(s,x,F) ∧ rd_entry0_sat_l(v,y,G) ∧ x ∈ y⟫

private theoremₛ dj_color_delta_l {d} (κ l n m q r P D F G A B t : Term d) :
    (dj_color_m κ l n m q r P D F G A B t).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (cp0_delta_l ..) <| .conj (cp0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (.mem ..)

section Placement
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 支撑并集的递增枚举及两张原位投影。 -/
theoremₛ Dj_seeds_d.merge_l {ω K j b n m s v}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (hn : M.mem n ω) (hm : M.mem m ω)
    (ss : Dj_seeds_d Z K j b n s) (vv : Dj_seeds_d Z K j b m v) :
    ∃ l e q r, M.mem l ω ∧ Dj_seeds_d Z K j b l e ∧ Fn0_d n l q ∧ Fn0_d m l r ∧
      Cp0_d n l b q e s ∧ Cp0_d m l b r e v ∧
      ∀ i a, Rd_entry_d i a e → (∃ u, Rd_entry_d u a s) ∨ ∃ u, Rd_entry_d u a v := by
  have support {n s} (hn : M.mem n ω) (seeds : Dj_seeds_d Z K j b n s) :
      ∃ C, Finite_d I ω C ∧ M.MemberSubset C b ∧ ∀ a, M.mem a C ↔ ∃ i, Rd_entry_d i a s := by
    obtain_dep ⟨p, tag⟩ := I.total n s
    exact nm_term_support_l Z (G := ω) hw ⟨n, s, n, tag, hn, hn, seeds.1, seeds.2.1⟩ tag
  obtain_dep ⟨C, fc, cb, rc⟩ := support hn ss
  obtain_dep ⟨D, fd, db, rd⟩ := support hm vv
  obtainₛ A, un := ⟪C ∪ D⟫
  have sub : M.MemberSubset A b := fun a ha => ((un a).mp ha).elim (cb a) (db a)
  obtain_dep ⟨l, e, hl, bij, inc⟩ := nm_support_order_l Z hw ob (ZF.finite_union_l I Z hw fc fd un) sub
  obtainₛ g, inv, rev := ⟪invₛ(e)⟫ via bij
  have project {n s} (fs : Fn0_d n b s) (bound : ∀ i a, Rd_entry_d i a s → M.mem a A) :
      ∃ q, Fn0_d n l q ∧ Cp0_d n l b q e s := by
    have src := fs.retarget_l bound
    obtain_dep ⟨q, comp⟩ := cp0_exists_l k src (fn0_of_function_l k inv.1.1)
    refine ⟨q, comp.1, fs, fun i hi => ?_⟩
    obtain_dep ⟨a, ab, ia⟩ := fs.2.1 i hi
    obtain_dep ⟨u, ul, au⟩ := inv.1.1.2.2 a (bound i a ia)
    exact ⟨u, ul, a, ab, (comp.value_l src (fn0_of_function_l k inv.1.1) ia).mpr au, (rev a u).mp au, ia⟩
  obtain_dep ⟨q, fq, cs⟩ := project ss.1 (fun i a ia => (un a).mpr (.inl ((rc a).mpr ⟨i, ia⟩)))
  obtain_dep ⟨r, fr, cv⟩ := project vv.1 (fun i a ia => (un a).mpr (.inr ((rd a).mpr ⟨i, ia⟩)))
  have cover i a (ia : Rd_entry_d i a e) :=
    ((un a).mp (bij.1.1.output_mem_of_pairMember ia)).imp (rc a).mp (rd a).mp
  exact ⟨l, e, q, r, hl, ⟨fn0_of_function_l k (bij.1.1.mono_target_l I sub), inc,
    fun i a ia => (cover i a ia).elim (fun ⟨u, ua⟩ => ss.2.2 u a ua) (fun ⟨u, ua⟩ => vv.2.2 u a ua)⟩,
    fq, fr, cs, cv, cover⟩

private theoremₛ dj_project_value_l {κ l n q e s P F t p u x y b r}
    (space : M.IsFunctionSpace I P n κ) {X} (ff : Fn0_d P X F) (pair : KPair_d M t F s)
    (fq : Fn0_d n l q) (fe : Fn0_d l b e) (cs : Cp0_d n l b q e s)
    (fu : Fn0_d l κ u) (read : ∀ i z, Rd_entry_d i z u ↔ ∃ a, Rd_entry_d i a e ∧ Rd_entry_d a z p)
    (cr : Cp0_d n l κ q u r) (rx : Rd_entry_d r x F) (ev : Nm_eval_d p t y) : x = y := by
  obtain_dep ⟨F', s', v, tag, vy, graph⟩ := ev
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
  have fv := fn0_of_function_l k ((space v).mp (ff.bound_l vy).1)
  have eq : r = v := by
    apply cr.1.ext_l Z.1 fv
    intro i hi
    obtain_dep ⟨a, _, ia⟩ := cr.1.2.1 i hi
    obtain_dep ⟨j, _, ij⟩ := fq.2.1 i hi
    obtain_dep ⟨d, jd, da⟩ := (read j a).mp ((cr.value_l fq fu ij).mp ia)
    exact ⟨a, ia, (graph i a).mpr ⟨d, (cs.value_l fq fe ij).mpr jd, da⟩⟩
  exact (fn0_function_l k ff).1.2 r x y rx (eq.symm ▸ vy)

end Placement

variable (Z : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l Z
local_alias "k" => ZF.modelsKP z
local_alias "I" => kp_pair_l k

/-- 把同一支撑上的逐点比较送到外部安放得到的两个值，允许代表函数的
值域超出原测度层。 -/
theoremₛ dj_merge_eval_l (z : M.Models ZF)
    {κ H X ℓ l n m q r P D F J e s v t u}
    (ok : M.IsOrdinal κ) (hk : M.MemberSubset H κ)
    (sp : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP z)) P n κ)
    (sd : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP z)) D m κ)
    (ff : Fn0_d P X F) (fj : Fn0_d D X J) (ts : KPair_d M t F s) (uv : KPair_d M u J v)
    (fe : Fn0_d l ℓ e) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) e l)
    (fq : Fn0_d n l q) (fr : Fn0_d m l r) (cs : Cp0_d n l ℓ q e s) (cv : Cp0_d m l ℓ r e v)
    (cover : ∀ i a, Rd_entry_d i a e → (∃ w, Rd_entry_d w a s) ∨ ∃ w, Rd_entry_d w a v)
    (pos : ∀ w, Fn0_d l H w → M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP z)) w l →
      ∃ s' v' x y, Cp0_d n l κ q w s' ∧ Cp0_d m l κ r w v' ∧
        Rd_entry_d s' x F ∧ Rd_entry_d v' y J ∧ M.mem x y) :
    Nm_edge_d z H t u := by
  refine ⟨F, s, J, v, ts, uv, ?_⟩
  rintro p ⟨⟨A₀, fp⟩, ip⟩ cp dp x y ex ey
  have fe' := fe.retarget_l (C := A₀) fun i a ia => by
    obtain_dep ⟨_, ax⟩ := (cover i a ia).elim (fun ⟨w, wa⟩ => cp w a wa) (fun ⟨w, wa⟩ => dp w a wa)
    exact fp.input_mem_of_pairMember ax
  have fk := fn0_of_function_l (ZF.modelsKP z) fp
  obtain_dep ⟨w, comp⟩ := cp0_exists_l (ZF.modelsKP z) fe' fk
  have val := fun i a => comp.entry_l (x := i) (z := a) fe' fk
  have fw := comp.1.mono_target_l (hk)
  have iw : M.IsIncreasingOrdinalSequence I w l := by
    have funw := fn0_function_l (ZF.modelsKP z) fw
    refine ⟨⟨⟨inc.1.1.1, funw.1, funw.2.1⟩, fun _ _ _ ia => ok.mem (fw.bound_l ia).2⟩, ?_⟩
    intro i hi j hj ij a b ia jb
    obtain_dep ⟨c, ic, ca⟩ := (val i a).mp ia
    obtain_dep ⟨d, jd, db⟩ := (val j b).mp jb
    balance [ip, inc.2]
  obtain_dep ⟨w₁, w₂, x', y', cq, cr, wx, wy, xy⟩ :=
    pos w comp.1 iw
  have eqx := dj_project_value_l z sp ff ts fq fe cs fw val cq wx ex
  have eqy := dj_project_value_l z sd fj uv fr fe cv fw val cr wy ey
  exact eqx ▸ eqy ▸ xy

theoremₛ Dj_history_d.measure_edge_l
    {ω κ X U α L Q G K V o c R j b Y W d S f ℓ l n m q r P D F J F' J' e s v t u}
    (h : Dj_history_d k κ X U α L Q G K V)
    (hw : M.IsOmega ω) (sample : Nm_sample_d I ω κ U) (zero : ∀ x, ¬ M.mem x o)
    (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S) (oj : It_map_d G o j f)
    (hl : M.mem l ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (sp : M.IsFunctionSpace I P n κ) (sd : M.IsFunctionSpace I D m κ)
    (px : M.mem P X) (dx : M.mem D X) (ff fj)
    (ff' : Rd_entry_d F F' f) (jj' : Rd_entry_d J J' f) (ts uv fe) (inc : M.IsIncreasingOrdinalSequence I e l) (fq fr cs cv cover)
    (test : Dj_probe_d z K j b W l (fun w => Fn0_d l b w →
      ∃ s' v' x y, Cp0_d n l b q w s' ∧ Cp0_d m l b r w v' ∧
        Rd_entry_d s' x F' ∧ Rd_entry_d v' y J' ∧ M.mem x y)) :
    ∃ H, M.mem H U ∧ Nm_edge_d z H t u := by
  have st := (h.stages o κ X U c R so).1
  obtain_dep ⟨_, _, lev⟩ := st.level
  have fn := h.arrow_function_l oj so sj
  obtain_dep ⟨A, ax, ta, fa⟩ := ja_transitive_enclosure_l z lev (fn.input_mem_of_pairMember ff')
  obtain_dep ⟨B, bx, tb, jb⟩ := ja_transitive_enclosure_l z lev (fn.input_mem_of_pairMember jj')
  obtain_dep ⟨A', _, aa⟩ := fn.2.2 A ax
  obtain_dep ⟨B', _, bb⟩ := fn.2.2 B bx
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  obtain_dep ⟨D', _, dd⟩ := fn.2.2 D dx
  have fixed a (ha : M.mem a ω) := h.fixed_l z oj so.1 (hw.subset_limitOrdinal k st.limit_l a ha)
  have sub := st.ordinal.transitive l (hw.subset_limitOrdinal k st.limit_l l hl)
  have qq := h.fixed_tuple_l z oj so sj hw hn (fq.mono_target_l sub)
  have rr := h.fixed_tuple_l z oj so sj hw hm (fr.mono_target_l sub)
  let ρ (a P D F J A B : M.Domain) : Env M 12 :=
    ⟨fun i => [a,l,n,m,q,r,P,D,F,J,A,B].get i, fun _ => a⟩
  let φ : Delta0UnarySchema 12 := {
    code := closedₛ dj_color_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest
    delta0 := deltaₛ dj_color_delta_l .. }
  have sat a P D F J A B w : φ.toUnarySchema.denote (ρ a P D F J A B) w ↔
      Dj_color_d a l n m q r P D F J A B w := readₛ dj_color_sat_l z.1 ..
  have params : ∀ i, Rd_entry_d ((ρ κ P D F J A B).bound i) ((ρ b P' D' F' J' A' B').bound i) f :=
    Fin.cases (h.critical o j f κ b oj so.1 sj.1) (Fin.cases (fixed l hl) (Fin.cases (fixed n hn)
      (Fin.cases (fixed m hm) (Fin.cases qq (Fin.cases rr (Fin.cases pp (Fin.cases dd
        (Fin.cases ff' (Fin.cases jj' (Fin.cases aa (Fin.cases bb (fun i => i.elim0))))))))))))
  have read w (hit : Fn0_d l b w → ∃ s' v' x y, Cp0_d n l b q w s' ∧ Cp0_d m l b r w v' ∧
      Rd_entry_d s' x F' ∧ Rd_entry_d v' y J' ∧ M.mem x y) (fw : Fn0_d l b w) :
      φ.toUnarySchema.denote (ρ b P' D' F' J' A' B') w := by
    obtain_dep ⟨s', v', x, y, qs, rv, sx, vy, xy⟩ := hit fw
    have ps := (h.tuple_space_l z oj so sj hw hn sp pp s').mpr (fn0_function_l k qs.1)
    have dv := (h.tuple_space_l z oj so sj hw hm sd dd v').mpr (fn0_function_l k rv.1)
    have xa := (rd_entry_transitive_l (h.trans_image_l z so sj oj aa ta) ((h.mem_iff_l oj ff' aa).mp fa) sx).2
    have yb := (rd_entry_transitive_l (h.trans_image_l z so sj oj bb tb) ((h.mem_iff_l oj jj' bb).mp jb) vy).2
    exact (sat b P' D' F' J' A' B' w).mpr ⟨s', ps, v', dv, x, xa, y, yb, qs, rv, sx, vy, xy⟩
  obtain_dep ⟨H, hc, pos⟩ := h.measure_test_l Z hw sample zero so sj oj hl φ _ _ params (by
    rcases test with ⟨w, seeds, hit⟩ | ⟨i, w, E, succ, seeds, ew, hit⟩
    · exact .inl ⟨w, seeds, read w hit⟩
    · exact .inr ⟨i, w, E, succ, seeds, ew, fun a ha t app => read t (hit a ha t app)⟩)
  refine ⟨H, hc, dj_merge_eval_l z st.ordinal (st.ultra.base.bounds H hc) sp sd ff fj ts uv
    fe inc fq fr cs cv cover ?_⟩
  intro w fw iw
  obtain_dep ⟨w₁, _, w₂, _, x, _, y, _, edge⟩ := (sat κ P D F J A B w).mp (pos w fw iw)
  exact ⟨w₁, w₂, x, y, edge⟩

end YesMetaZFC.SetTheory.InnerModel
