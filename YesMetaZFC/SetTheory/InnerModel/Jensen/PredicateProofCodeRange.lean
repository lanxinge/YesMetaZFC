import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeParameters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition

/-! # 有限序数叶参数决定初等图中的原像

沿真实推导逐行回拉代码：标签是固定的标准数码，配对和三元组由有界公式
保持。根码有原像后，使用同一个 Σ₁ 求值式回拉该元素，唯一性核对所得像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem ra_pc_rud_range_l (k : M.Models KP) {c X A R d Y B S j a b e u v w t : M.Domain}
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (map : Spred_s1map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (cl : Rd_closed_d X) (f : Rd_sym) (au : M.PairMember I a u j) (bv : M.PairMember I b v j)
    (ew : M.PairMember I e w j) (val : Rd_fun_d f u v w t) : ∃ x, M.PairMember I x t j := by
  let fn := map.inject.1
  obtain_dep ⟨x, hx, valx⟩ := cl.exists_l k f (fn.input_mem_of_pairMember au)
    (fn.input_mem_of_pairMember bv) (fn.input_mem_of_pairMember ew)
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
  let p : Formula 1 4 := rd_graph_m f (.bound 3) (.bound 2) (.bound 1) .newest
  let env (a b c x : M.Domain) : Env M 4 := ⟨fun i => [x, c, b, a].get i, fun _ => x⟩
  have sat a b c x : Formula.satisfies (env a b c x) p ↔ Rd_fun_d f a b c x := rd_graph_sat_l k ..
  have read := spred_s1_delta_l I k sx sy map tx ty (p := p) (rd_graph_delta_l ..)
    (rd_graph_closed_l f (.bound 3 : Term 4) (.bound 2) (.bound 1) .newest rfl rfl rfl rfl)
    (env a b e x) (env u v w y) (Fin.cases xy (Fin.cases ew (Fin.cases bv (Fin.cases au (fun i => i.elim0)))))
  exact ⟨x, rd_fun_unique_l k.1 ((sat u v w y).mp (read.mp ((sat a b e x).mpr valx))) val ▸ xy⟩

private set_predicate Ra_pc_preimage_d / ra_pc_preimage_m (F j n) in M using I :=
  ⟪∀ c x, Pc_at_d(F, n, c, x) → ∃ a, Formula.satisfies_orderedPairMem_iff(a, c, j)⟫

/-- 若某份局部推导的有限序数参数都在像中，推导的值也有原像。 -/
theorem ra_pc_param_range_l (Z : M.Models ZF) {ω a b X A Y B j y P : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (hx : Ja_value_d A a X) (hy : Ja_value_d B b Y)
    (ed : Spred_s1_emb_d I X A Y B j) (h : Ra_pc_param_d (ZF.modelsKP Z) ω B Y y P)
    (cover : ∀ p, M.mem p P → ∃ q, M.PairMember I q p j) : ∃ x, M.PairMember I x y j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have cx := (ja_value_closed_l K oa hx).1
  have cy := ja_value_closed_l K ob hy
  obtain_dep ⟨s, R, t, S, sx, sy, map⟩ := ed
  let fn := map.inject.1
  obtain_dep ⟨_, c, T, hT, F, _, n, _, cert, _, value, leaves⟩ := h
  obtain_dep ⟨x₀, hx₀⟩ := sx.1.2.1
  have tag {l : Nat} {p : M.Domain} (hp : Num_d l p) : ∃ q, M.PairMember I q p j := by
    have hpX := ja_natural_mem_l Z hx hx₀ (num_natural_l Z.1 hp)
    obtain_dep ⟨q, _, pq⟩ := fn.2.2 p hpX
    let ρ₁ (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    let f : Formula 1 1 := num0_m l .newest
    have read a : Formula.satisfies (ρ₁ a) f ↔ Num_d l a := num0_sat_l Z.1 ..
    have tr := spred_s1_delta_l I k sx sy map tx ty (p := f) (num0_delta_l ..)
      (num0_closed_l l (.newest : Term 1) rfl) (ρ₁ p) (ρ₁ q) (fun _ => pq)
    exact ⟨p, num_unique_l Z.1 ((read q).mp (tr.mp ((read p).mpr hp))) hp ▸ pq⟩
  have rud (f : Rd_sym) {a b c x : M.Domain} (ha : ∃ u, M.PairMember I u a j)
      (hb : ∃ v, M.PairMember I v b j) (hc : ∃ w, M.PairMember I w c j) (fval : Rd_fun_d f a b c x) :
      ∃ p, M.PairMember I p x j := by
    obtain_dep ⟨u, ua⟩ := ha
    obtain_dep ⟨v, vb⟩ := hb
    obtain_dep ⟨w, wc⟩ := hc
    balance [ra_pc_rud_range_l]
  let ρ : Env M 2 := ⟨fun i => [j, F].get i, fun _ => Y⟩
  let φ : UnarySchema 2 := { code := closedₛ ra_pc_preimage_m (𝒞 := 𝒞) (.bound 2) (.bound 1) .newest }
  have sat i : φ.denote ρ i ↔ Ra_pc_preimage_d I F j i := by
    simp only [φ, schema_read, ra_pc_preimage_sat_l I Z.1]; rfl
  have all := (KPi.models_iff_l.mp K).2 φ ρ (by
    intro i ih
    apply (sat i).mpr
    intro q z row
    have child {l w} (r : Pc_read_d F i l w) : ∃ p, M.PairMember I p l j := by
      obtain_dep ⟨m, mi, rec⟩ := r
      exact (sat m).mp (ih m mi) l w rec
    have current := cert.at_l row
    rcases current.2.2.2.2 with ⟨b, bT, _, _, l, _⟩ | ⟨a, _, _, _, ⟨p, _, nt, pq⟩, rec, _⟩ | ⟨_, _, h⟩
    · obtain_dep ⟨p, hp, row⟩ := row
      have bp := (leaves b).mpr ⟨bT, p, hp, i, current.1, q, current.2.1, z, current.2.2.1, row, l⟩
      obtain_dep ⟨e, _, ne, eq⟩ := l
      balance [rud, tag, cover, rd_opair_value_l, k.1]
    · balance [rud, tag, child, rd_opair_value_l, k.1]
    · obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨p, _, r, _, nt, ar, qr⟩, pa, pb, pd, _⟩ := h
      have rr := rud .triple (child pa) (child pb) (child pd) (rd_triple_value_l k.1 ar)
      exact rud .opair (tag nt) rr (tag nt) (rd_opair_value_l k.1 qr)) n
  obtain_dep ⟨c', cc⟩ := (sat n).mp all c y value
  let u : {x // M.mem x X} := ⟨c', fn.input_mem_of_pairMember cc⟩
  let v : {x // M.mem x Y} := ⟨c, fn.output_mem_of_pairMember cc⟩
  let y' : {x // M.mem x Y} := ⟨y, ty T hT y (cert.at_l value).2.2.1⟩
  let ξ : Env (smdl_structure_l I (R := R) sx.1.2.1) 1 := ⟨fun _ => u, fun _ => u⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 1 := ⟨fun _ => v, fun _ => v⟩
  have satY := (pr_pc_sat_l I Z sy ty cy (η.push y')).mpr ⟨T, hT, F, n, cert, value⟩
  have ex := map.source (.existsE pr_pc_m) pr_pc_closed_l (.existsE pr_pc_sigma1_l) ξ η (fun _ => cc)
  obtain_dep ⟨x, satX⟩ := (Formula.satisfies_exists_iff ..).mp (ex.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨y', satY⟩))
  obtain_dep ⟨z, hz, xz⟩ := fn.2.2 x.val x.property
  have satZ := (map.source pr_pc_m pr_pc_closed_l pr_pc_sigma1_l (ξ.push x) (η.push ⟨z, hz⟩)
    (Fin.cases xz (fun _ => cc))).mp satX
  obtain_dep ⟨U, _, G, m, hg, val⟩ := (pr_pc_sat_l I Z sy ty cy (η.push ⟨z, hz⟩)).mp satZ
  exact ⟨x.val, ra_pc_unique_l Z hg cert val value ▸ xz⟩

private set_predicate Ra_finite_range_d / ra_finite_range_m (j P) in M using I :=
  ⟪(∀ a ∈ P, ∃ b, Formula.satisfies_orderedPairMem_iff(b, a, j)) → ∃ Q, Formula.satisfies_orderedPairMem_iff(Q, P, j)⟫

/-- 一个内部有限集合的各元素都在像中时，集合本身也在像中。 -/
theorem spred_s1_finite_range_l (Z : M.Models ZF) {ω c X A R d Y B S j P : M.Domain} (hw : M.IsOmega ω)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (map : Spred_s1map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (cl : Rd_closed_d X) (fin : Finite_d I ω P) (cover : ∀ p, M.mem p P → ∃ q, M.PairMember I q p j) :
    ∃ Q, M.PairMember I Q P j := by
  let k := ZF.modelsKP Z
  let φ : UnarySchema 1 := { code := closedₛ ra_finite_range_m (𝒞 := 𝒞) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => j, fun _ => Y⟩
  have sat P : φ.denote ρ P ↔ Ra_finite_range_d I j P := by
    simp only [φ, schema_read, ra_finite_range_sat_l I]; rfl
  have rud f {a b c x : M.Domain} (ha : ∃ u, M.PairMember I u a j)
      (hb : ∃ v, M.PairMember I v b j) (hc : ∃ w, M.PairMember I w c j) (h : Rd_fun_d f a b c x) :
      ∃ p, M.PairMember I p x j := by
    obtain_dep ⟨u, ua⟩ := ha
    obtain_dep ⟨v, vb⟩ := hb
    obtain_dep ⟨w, wc⟩ := hc
    balance [ra_pc_rud_range_l]
  refine (sat P).mp (ZF.finite_ind_l I Z hw φ ρ ?_ ?_ P fin) cover
  · intro e he
    apply (sat e).mpr
    intro _
    obtain_dep ⟨a, ha⟩ := sx.1.2.1
    obtain_dep ⟨b, _, ab⟩ := map.inject.1.2.2 a ha
    have v : Rd_fun_d .diff b b b e := fun t =>
      iff_of_false (he t) (fun h => h.2 h.1)
    exact rud .diff ⟨a, ab⟩ ⟨a, ab⟩ ⟨a, ab⟩ v
  · intro P a Q _ ih ins
    apply (sat Q).mpr
    intro hc
    have p := (sat P).mp ih (fun b hb => hc b ((ins b).mpr (.inl hb)))
    have a' := hc a ((ins a).mpr (.inr rfl))
    obtain_dep ⟨A, hA⟩ := KP.exists_pair k a a
    obtain_dep ⟨B, hB⟩ := KP.exists_pair k P A
    have ar := rud .pair a' a' a' hA
    have br := rud .pair p ar p hB
    have v : Rd_fun_d .union B B B Q := fun t => (ins t).trans ⟨fun h => h.elim
        (fun h => ⟨P, (hB P).mpr (.inl rfl), h⟩)
        (fun h => ⟨A, (hB A).mpr (.inr rfl), (hA t).mpr (.inl h)⟩),
      fun ⟨x, h, tx⟩ => ((hB x).mp h).elim (fun eq => .inl (eq ▸ tx))
        (fun eq => .inr (((hA t).mp (eq ▸ tx)).elim id id))⟩
    balance [rud]

end YesMetaZFC.SetTheory.InnerModel
