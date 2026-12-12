import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace

/-! # 有限赋值空间的有界证书

用一个实际函数图记录从零到给定长度的全部空间。零处是空函数的单集，
后继处恰好添加一个坐标。核验这些方程便足以恢复完整赋值空间。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

set_predicate Ra_fs_zero_d / ra_fs_zero_m (E) in M :=
  ⟪∃ z ∈ E, num0_sat_l[0] (z) ∧ ∀ f ∈ E, Formula.satisfies_extensionalEq_iff_eq(f, z)⟫

set_predicate Ra_fs_next_d / ra_fs_next_m (i X E D) in M :=
  ⟪(∀ g ∈ D, ∃ f ∈ E, ∃ x ∈ X, Ra_fs_append_d(i, f, g, x)) ∧
    (∀ f ∈ E, ∀ x ∈ X, ∃ g ∈ D, Ra_fs_append_d(i, f, g, x))⟫

set_predicate Ra_fs_cert_d / ra_fs_cert_m (X b E m D H) in M :=
  ⟪KP.n0_sat_l(b) ∧ KP.succ0_sat_l(m, b) ∧ Fn0_d(m, D, H) ∧
    (∃ z ∈ m, num0_sat_l[0] (z) ∧ ∃ B ∈ D, rd_entry0_sat_l(z, B, H) ∧ Ra_fs_zero_d(B)) ∧
    (∀ i ∈ b, ∃ j ∈ m, KP.succ0_sat_l(j, i) ∧ ∃ B ∈ D, ∃ F ∈ D,
      rd_entry0_sat_l(i, B, H) ∧ rd_entry0_sat_l(j, F, H) ∧ Ra_fs_next_d(i, X, B, F)) ∧
    rd_entry0_sat_l(b, E, H)⟫

theorem ra_fs_cert_delta_l {d} (X b E m D H : Term d) : (ra_fs_cert_m X b E m D H).IsDelta0 := by
  refine .conj (KP.n0_delta_l _) <| .conj (KP.succ0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj ?_ <|
    .conj ?_ (rd_entry0_delta_l ..)
  · exact .existsMem _ <| .conj (num0_delta_l ..) <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <|
      .existsMem _ <| .conj (num0_delta_l ..) (.forallMem _ (.atom ..))
  · exact .forallMem _ <| .existsMem _ <| .conj (KP.succ0_delta_l ..) <| .existsMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj
        (.forallMem _ (.existsMem _ (.existsMem _ (ra_fs_append_delta_l ..))))
        (.forallMem _ (.forallMem _ (.existsMem _ (ra_fs_append_delta_l ..))))

private theorem ra_fs_zero_iff_l (Z : M.Models ZF) {X E e : M.Domain} (he : Num_d 0 e) :
    Ra_fs_zero_d E ↔ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E e X := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have empty : M.IsSetFunctionFromTo I e e X :=
    ⟨(Structure.IsSequenceOfLength.empty I he).2.1, (Structure.IsSequenceOfLength.empty I he).2.2,
      fun i hi => (he i hi).elim⟩
  have eq f (hf : M.IsSetFunctionFromTo I f e X) : f = e :=
    Z.1.eq_of_empty_l (fun p hp => by
      obtain_dep ⟨i, x, h⟩ := hf.1.1 p hp
      exact he i (hf.input_mem_of_pairMember ⟨p, h, hp⟩)) he
  constructor
  · rintro ⟨z, zE, hz, sing⟩
    have ze := num_unique_l Z.1 hz he
    subst z
    exact fun f => ⟨fun hf => (sing f hf).symm ▸ empty, fun hf => (eq f hf).symm ▸ zE⟩
  · intro h
    exact ⟨e, (h e).mpr empty, he, fun f hf => eq f ((h f).mp hf)⟩

private theorem ra_fs_next_iff_l (Z : M.Models ZF) {i j X E D : M.Domain} (oi : M.IsOrdinal i)
    (hs : M.SuccessorOf j i) (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E i X) :
    Ra_fs_next_d i X E D ↔ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) D j X := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have add {f g x : M.Domain} (hf : M.IsSetFunctionFromTo I f i X) (hx : M.mem x X)
      (h : Ra_fs_append_d i f g x) : M.IsSetFunctionFromTo I g j X := by
    obtain_dep ⟨p, hp⟩ := I.total i x
    have mem := h.mem_l hp Z.1
    have graph a b : M.PairMember I a b g ↔ M.PairMember I a b f ∨ (a = i ∧ b = x) := by
      constructor
      · rintro ⟨q, qab, hq⟩
        exact ((mem q).mp hq).elim (fun hq => .inl ⟨q, qab, hq⟩) (fun eq => .inr (I.injective (eq ▸ qab) hp))
      · rintro (⟨q, qab, hq⟩ | ⟨rfl, rfl⟩)
        · exact ⟨q, qab, (mem q).mpr (.inl hq)⟩
        · exact ⟨p, hp, (mem p).mpr (.inr rfl)⟩
    have rel : M.IsSetRelation I g := fun p' hp' => ((mem p').mp hp').elim (hf.1.1 p') (fun eq => ⟨i, x, eq.symm ▸ hp⟩)
    obtain_dep ⟨G, hG, rd⟩ := (show M.IsSequenceOfLength I f i from ⟨oi, hf.1, hf.2.1⟩).exists_append
      k I (KP.successor_isOrdinal k oi hs) hs (value := x)
    have eq := hG.2.1.1.eq_of_pairMember_iff Z.1 rel (fun a b => (rd a b).trans (graph a b).symm)
    have fn : M.IsSetFunctionFromTo I G j X := ⟨hG.2.1, hG.2.2, fun a ha => by
      obtain_dep ⟨b, hb⟩ := (hG.2.2 a).mp ha
      exact ⟨b, ((rd a b).mp hb).elim hf.output_mem_of_pairMember (fun h => h.2.symm ▸ hx), hb⟩⟩
    exact eq ▸ fn
  constructor
  · intro next g
    constructor
    · intro hg
      obtain_dep ⟨f, hf, x, hx, app⟩ := next.1 g hg
      exact add ((hE f).mp hf) hx app
    · intro hg
      obtain_dep ⟨f, x, hf, hx, app⟩ := ra_fs_append_decomp_l Z hs hg
      obtain_dep ⟨G, hG, app'⟩ := next.2 f ((hE f).mpr hf) x hx
      obtain_dep ⟨p, hp⟩ := I.total i x
      have eq := Z.1.eq_of_same_members G g fun a => (app'.mem_l hp Z.1 a).trans (app.mem_l hp Z.1 a).symm
      exact eq ▸ hG
  · intro hD
    refine ⟨fun g hg => ?_, fun f hf x hx => ?_⟩
    · obtain_dep ⟨f, x, hf, hx, app⟩ := ra_fs_append_decomp_l Z hs ((hD g).mp hg)
      exact ⟨f, (hE f).mpr hf, x, hx, app⟩
    · obtain_dep ⟨p, hp⟩ := I.total i x
      obtain_dep ⟨g, ins⟩ := KP.exists_insert k f p
      have app : Ra_fs_append_d i f g x := ⟨fun p hp => (ins p).mpr (.inl hp), p, (ins p).mpr (.inr rfl), hp,
        fun a => (ins a).mp⟩
      exact ⟨g, (hD g).mpr (add ((hE f).mp hf) hx app), app⟩

variable (k : M.Models KP) in
private set_predicate Ra_fs_stage_d / ra_fs_stage_m (m H X i) in M using k.1, (kp_pair_l k) :=
  ⟪i ∈ m → ∀ E, rd_entry0_sat_l(i, E, H) → Formula.satisfies_isFunctionSpace_iff(E, i, X)⟫

/-- 核验零处与后继方程即得到完整函数空间，适用于非标准有限长度。 -/
theorem Ra_fs_cert_d.space_l (Z : M.Models ZF) {ω X b E m D H : M.Domain} (hw : M.IsOmega ω)
    (h : Ra_fs_cert_d X b E m D H) : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E b X := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ow := hw.isOrdinal k
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  obtain_dep ⟨bn, hs, fn, ⟨e, _, he, B, _, eB, zero⟩, step, edge⟩ := h
  have bw : M.mem b ω := (hw'.eq_l Z.1 hw) ▸ (nat b).mpr bn
  let φ : UnarySchema 3 := { code := closedₛ ra_fs_stage_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases H (fun _ => m)), fun _ => X⟩
  have sat i : φ.denote ρ i ↔ Ra_fs_stage_d k m H X i := by
    simp only [φ, schema_read]
    exact ra_fs_stage_sat_l k ..
  apply (sat b).mp (hw.induction (fun i => φ.denote ρ i) (ZF.separation_exists_d Z φ ρ ω) ?_ ?_ b bw)
    hs.predecessor_mem E edge
  · intro z hz
    apply (sat z).mpr
    have eq : z = e := Z.1.eq_of_empty_l hz he
    subst z
    intro _ F hF
    have eq := (fn0_function_l k fn).1.2 e F B hF eB
    exact eq.symm ▸ (ra_fs_zero_iff_l Z he).mp zero
  · intro i iw ih j sj
    apply (sat j).mpr
    intro jm F hF
    have ib : M.mem i b := ((hs j).mp jm).elim
      (fun h => (ow.mem bw).transitive j h i sj.predecessor_mem)
      (fun e => Z.1.eq_of_same_members j b e ▸ sj.predecessor_mem)
    obtain_dep ⟨j', _, sj', A, _, B, _, iA, jB, next⟩ := step i ib
    have eq := sj'.eq Z.1 sj
    subst j'
    have eq := (fn0_function_l k fn).1.2 j F B hF jB
    subst F
    exact (ra_fs_next_iff_l Z (ow.mem iw) sj ((sat i).mp ih ((hs i).mpr (.inl ib)) A iA)).mp next

/-- 完整有限赋值空间的整份有界证书都在原 Jensen 层。 -/
theorem ja_finite_space_cert_l (Z : M.Models ZF) {ω A α C X b E : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hx : M.mem X C) (bw : M.mem b ω)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E b X) :
    ∃ m D H, M.mem m C ∧ M.mem D C ∧ M.mem H C ∧ Ra_fs_cert_d X b E m D H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  let ow := hw.isOrdinal k
  have cl := (ja_value_closed_l K oa hC).1
  obtain_dep ⟨w, hw', wnat⟩ := KPi.exists_omega_l K
  have nat i : M.mem i ω ↔ KP.N0_d i := (hw'.eq_l Z.1 hw) ▸ wnat i
  obtain_dep ⟨m, hs, mw⟩ := hw.1.2 b bw
  let φ : BinarySchema 1 := { code := closedₛ Formula.isFunctionSpace kpair_convention_l .newest (.bound 1) (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have sat i F : φ.denote ρ i F ↔ M.IsFunctionSpace I F i X := by
    simp only [φ, schema_read, Formula.satisfies_isFunctionSpace_iff I Z.1]; rfl
  have ex i (hi : M.mem i m) := ja_finite_space_l Z hw oa hC hx (ow.transitive m mw i hi)
  have uniq {i F G : M.Domain} (hf : M.IsFunctionSpace I F i X) (hg : M.IsFunctionSpace I G i X) :
      F = G := Z.1.eq_of_same_members F G fun f => (hf f).trans (hg f).symm
  obtain_dep ⟨H, hn, read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := m) (target := C)
    (fun i hi => (ex i hi).imp (fun F h => (sat i F).mpr h.2))
    (fun i _ F G h g => uniq ((sat i F).mp h) ((sat i G).mp g))
    (fun i F hi h => by
      obtain_dep ⟨G, gC, hg⟩ := ex i hi
      exact (uniq hg ((sat i F).mp h)) ▸ gC)
  have hc := rd_finite_seq_mem_l Z hw cl hx mw hn
  obtain_dep ⟨D, dc, ran⟩ := cl.exists_l k .range hc hc hc
  have fn : Fn0_d m D H := fn0_of_function_l k ⟨hn.1, hn.2.1, fun i hi => by
    obtain_dep ⟨F, _, hF⟩ := hn.2.2 i hi
    exact ⟨F, (ran F).mpr ⟨i, hF⟩, hF⟩⟩
  obtain_dep ⟨e, he, ew⟩ := hw.1.1
  have em : M.mem e m := by
    rcases ow.compare_eq_l Z.1 ew bw with eq | lt | gt
    · exact eq.symm ▸ hs.predecessor_mem
    · exact (hs e).mpr (.inl lt)
    · exact (he b gt).elim
  obtain_dep ⟨B, bD, eB⟩ := fn.2.1 e em
  refine ⟨m, D, H, ja_natural_mem_l Z hC hx ((nat m).mp mw), dc, hc, (nat b).mp bw, hs, fn,
    ⟨e, em, he, B, bD, eB, (ra_fs_zero_iff_l Z he).mpr ((sat e B).mp ((read e B).mp eB).2)⟩,
    ?_, (read b E).mpr ⟨hs.predecessor_mem, (sat b E).mpr hE⟩⟩
  intro i ib
  obtain_dep ⟨j, sj, jw⟩ := hw.1.2 i (ow.transitive b bw i ib)
  have jm : M.mem j m := by
    rcases ow.compare_eq_l Z.1 jw bw with eq | lt | gt
    · exact eq.symm ▸ hs.predecessor_mem
    · exact (hs j).mpr (.inl lt)
    · rcases (sj b).mp gt with bi | eq
      · exact (KP.mem_irrefl_d k b ((ow.mem bw).transitive i ib b bi)).elim
      · exact (KP.mem_irrefl_d k b (Z.1.eq_of_same_members b i eq ▸ ib)).elim
  obtain_dep ⟨B, hb, iB⟩ := fn.2.1 i ((hs i).mpr (.inl ib))
  obtain_dep ⟨G, hg, jG⟩ := fn.2.1 j jm
  exact ⟨j, jm, sj, B, hb, G, hg, iB, jG, (ra_fs_next_iff_l Z ((ow.mem bw).mem ib) sj
    ((sat i B).mp ((read i B).mp iB).2)).mpr ((sat j G).mp ((read j G).mp jG).2)⟩

end YesMetaZFC.SetTheory.InnerModel
