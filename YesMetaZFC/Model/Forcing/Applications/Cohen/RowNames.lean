import YesMetaZFC.Model.Forcing.Applications.Cohen.RowSwap
import YesMetaZFC.Model.Forcing.Applications.Cohen.Coordinates

/-! # Cohen 行名及其对称性
自然数使用最大条件上的规范名。行名读取该行的真位，整个行族以最大条件加权。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Cr_bit_d[M] / cr_bit_m (i n l p) in M :=
  ⟪∃ a, kpair_sat_l(a, i, n) ∧ entry_sat_l(a, l, p)⟫

set_predicate Cr_entry_d[M] / cr_entry_m (b ω l i s p) in M :=
  ⟪∃ n ∈ ω, check_sat_l(b, n, s) ∧ cr_bit_sat_l(i, n, l, p)⟫

set_predicate Cr_name_d[M] / cr_name_m (B b ω l i t) in M :=
  ⟪name_sat_l(B, t) ∧ ∀ s p, entry_sat_l(s, p, t) ↔ p ∈ B ∧ cr_entry_sat_l(b, ω, l, i, s, p)⟫

private theorem cr_graph_l {B t : M.Domain} (h : Name_d M B t) :
    ∀ a, M.mem a t → ∃ x y, KPair_d M a x y := by
  obtain_dep ⟨S, ht, hS⟩ := h
  intro a ha
  obtain_dep ⟨x, y, hxy, _, _⟩ := hS t ht a ha
  exact ⟨x, y, hxy⟩

section
variable (hZF : M.Models ZF)
variable {B b ω l κ i j x y s t A F : M.Domain}
include hZF

theorem cr_name_exists_l (hb : M.mem b B) (i : M.Domain) : ∃ t, Cr_name_d M B b ω l i t := by
  let ρ : Env M 4 := (((⟨fun _ => b, fun _ => b⟩ : Env M 1).push ω).push l).push i
  let φ : BinarySchema 4 := { code := closedₛ cr_entry_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ s p : φ.denote ρ s p ↔ Cr_entry_d M b ω l i s p := readₛ cr_entry_sat_l hZF.1 _ _ _ _ _ _ _
  obtain_dep ⟨S, hS, hs⟩ := check_image_l hZF hb ω
  obtain_dep ⟨t, nt, _, ht⟩ := name_comp_l M hZF φ ρ B S hs
  refine ⟨t, nt, fun s p => (ht s p).trans ⟨?_, ?_⟩⟩
  · exact fun ⟨_, hp, e⟩ => ⟨hp, (hφ s p).mp e⟩
  · rintro ⟨hp, e⟩
    obtain_dep ⟨n, hn, nc, hp'⟩ := e
    exact ⟨(hS s).mpr ⟨n, hn, nc⟩, hp, (hφ s p).mpr ⟨n, hn, nc, hp'⟩⟩

theorem cr_name_unique_l (h : Cr_name_d M B b ω l i s) (k : Cr_name_d M B b ω l i t) : s = t := by
  exact entry_ext_l M hZF.1 (cr_graph_l h.1) (cr_graph_l k.1) (fun a p => (h.2 a p).trans (k.2 a p).symm)

/-- 行族名的条目由实际行名及共同基条件给出。 -/
theorem cr_family_name_l (hb : M.mem b B) (κ : M.Domain) :
    ∃ A, Name_d M B A ∧ ∀ t p, Entry_d M t p A ↔ p = b ∧
      ∃ i, M.mem i κ ∧ Cr_name_d M B b ω l i t := by
  let ρ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push b).push ω).push l
  let φ : BinarySchema 4 := { code := closedₛ cr_name_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ i t : φ.denote ρ i t ↔ Cr_name_d M B b ω l i t := readₛ cr_name_sat_l hZF.1 _ _ _ _ _ _ _
  obtain_dep ⟨S, hS⟩ := ZF.exists_functionalImageOn hZF φ ρ κ
    (fun i _ => (cr_name_exists_l (ω := ω) (l := l) hZF hb i).elim fun t ht => ⟨t, (hφ i t).mpr ht⟩)
    (fun i _ s t hs ht => cr_name_unique_l hZF ((hφ i s).mp hs) ((hφ i t).mp ht))
  have hs t : M.mem t S ↔ ∃ i, M.mem i κ ∧ Cr_name_d M B b ω l i t :=
    (hS t).trans (exists_congr fun i => and_congr_right fun _ => hφ i t)
  let η : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  obtain_dep ⟨A, hA, _, ha⟩ := name_comp_l M hZF BinarySchema.constantValue η B S
    (fun t ht => ((hs t).mp ht).elim fun _ h => h.2.1)
  refine ⟨A, hA, fun t p => (ha t p).trans ?_⟩
  rw [Formula.denote_constantValue_iff hZF.1, hs]
  exact ⟨fun ⟨hs, _, e⟩ => ⟨e, hs⟩, fun ⟨e, hs⟩ => ⟨hs, e.symm ▸ hb, e⟩⟩

variable {R : M.Domain}

private theorem cr_bit_swap_l
    (hf : ∀ p q, Entry_d M p q F → Cs_move_d i j p q)
    (xy : Swap_val_d i j x y) {n p q} (pq : Entry_d M p q F) :
    Cr_bit_d M x n l p ↔ Cr_bit_d M y n l q := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨a, ha⟩ := I.total x n
  obtain_dep ⟨c, hc⟩ := I.total y n
  have hbit (x a p : M.Domain) (ha : KPair_d M a x n) :
      Cr_bit_d M x n l p ↔ Entry_d M a l p := by
    constructor
    · rintro ⟨d, hd, dp⟩
      exact (kpair_unique_l M hZF.1 hd ha) ▸ dp
    · exact fun ap => ⟨a, ha, ap⟩
  rw [hbit x a p ha, hbit y c q hc]
  exact (hf p q pq).entry_l hZF.1 I.total ⟨x, y, n, ha, hc, xy⟩

/-- 交换条件的两行时，同一规则构造的实数名也严格交换。 -/
theorem cr_name_swap_l
    (h : Aut_d M B R B F) (hf : ∀ p q, Entry_d M p q F → Cs_move_d i j p q)
    (hb : Entry_d M b b F) (xy : Swap_val_d i j x y)
    (hs : Cr_name_d M B b ω l x s) (ht : Cr_name_d M B b ω l y t) :
    Nmap_d M F s t := by
  obtain_dep ⟨v, hv⟩ := nmap_exists_l M hZF F s
  have nv := nmap_name_l M hZF (fun p q pq => (h.domain p q pq).2) hv
  have read := nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hv
  have he a q : Entry_d M a q v ↔ M.mem q B ∧ Cr_entry_d M b ω l y a q := by
    rw [read]
    constructor
    · rintro ⟨r, p, rp, ra, pq⟩
      obtain_dep ⟨_, n, hn, nr, bp⟩ := (hs.2 r p).mp rp
      have re := nmap_unique_l M hZF.1 (check_ind_l M hZF) F r a r ra (aut_check_fixed_l hZF h hb nr)
      exact ⟨(h.domain p q pq).2, n, hn, re.symm ▸ nr, (cr_bit_swap_l hZF hf xy pq).mp bp⟩
    · rintro ⟨hq, n, hn, na, bq⟩
      obtain_dep ⟨p, pq⟩ := h.onto q hq
      exact ⟨a, p, (hs.2 a p).mpr ⟨(h.domain p q pq).1, n, hn, na,
        (cr_bit_swap_l hZF hf xy pq).mpr bq⟩, aut_check_fixed_l hZF h hb na, pq⟩
  exact cr_name_unique_l hZF (show Cr_name_d M B b ω l y v from ⟨nv, he⟩) ht ▸ hv

/-- 整个行族名逐条保持，交换的两行仍在同一族中。 -/
theorem cr_family_swap_l
    (h : Aut_d M B R B F) (hf : ∀ p q, Entry_d M p q F → Cs_move_d i j p q)
    (hb : Entry_d M b b F) (hi : M.mem i κ) (hj : M.mem j κ) (hA : Name_d M B A)
    (ha : ∀ t p, Entry_d M t p A ↔ p = b ∧ ∃ i, M.mem i κ ∧ Cr_name_d M B b ω l i t) :
    Nmap_d M F A A := by
  classical
  have swap {x} (hx : M.mem x κ) : ∃ y, M.mem y κ ∧ Swap_val_d i j x y := by
    by_cases hxi : x = i
    · exact ⟨j, hj, Or.inl ⟨hxi, rfl⟩⟩
    by_cases hxj : x = j
    · exact ⟨i, hi, Or.inr (Or.inl ⟨hxj, rfl⟩)⟩
    exact ⟨x, hx, Or.inr (Or.inr ⟨hxi, hxj, rfl⟩)⟩
  obtain_dep ⟨T, hT⟩ := nmap_exists_l M hZF F A
  have nt := nmap_name_l M hZF (fun p q pq => (h.domain p q pq).2) hT
  have e : T = A := entry_ext_l M hZF.1 (cr_graph_l nt) (cr_graph_l hA) (fun t p => by
    rw [nmap_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) hT, ha]
    constructor
    · rintro ⟨s, b', sb, st, bp⟩
      obtain_dep ⟨eq, x, hx, hs⟩ := (ha s b').mp sb
      subst b'
      obtain_dep ⟨y, hy, xy⟩ := swap hx
      obtain_dep ⟨v, hv⟩ := cr_name_exists_l (ω := ω) (l := l) hZF (h.domain b b hb).1 y
      have sv := cr_name_swap_l hZF h hf hb xy hs hv
      have e := nmap_unique_l M hZF.1 (check_ind_l M hZF) F s v t sv st
      exact ⟨h.functional b p b bp hb, y, hy, e ▸ hv⟩
    · rintro ⟨eq, y, hy, ht⟩
      subst p
      obtain_dep ⟨x, hx, yx⟩ := swap hy
      obtain_dep ⟨s, hs⟩ := cr_name_exists_l (ω := ω) (l := l) hZF (h.domain b b hb).1 x
      exact ⟨s, b, (ha s b).mpr ⟨rfl, x, hx, hs⟩, cr_name_swap_l hZF h hf hb yx.symm_l hs ht, hb⟩)
  exact e ▸ hT

variable {U : M.Domain → Prop} (O : Cond_order_d M B R B) (hU : Generic_d M B R B U)
local_alias "E" => extension_l M hZF B R B U

include O hU in
/-- 行名的每个元素来自被滤子赋为真的地模型自然数。 -/
theorem cr_name_val_l {r z : (E).Domain} (hb : M.mem b B) (hn : Cr_name_d M B b ω l i t)
    (hr : Qval_d M B R B U t r) (e : M.Domain → (E).Domain)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) :
    (E).mem z r ↔ ∃ n, M.mem n ω ∧ e n = z ∧ ∃ p, U p ∧ Cr_bit_d M i n l p := by
  constructor
  · intro h
    obtain_dep ⟨s, p, e', hp, sz⟩ := (qval_mem_l O hZF hU hr).mp h
    obtain_dep ⟨_, n, nω, ns, hbit⟩ := (hn.2 s p).mp e'
    exact_pack ⟨n, nω, qval_unique_l (hv n s ns) sz, p, hp, hbit⟩
  · rintro ⟨n, nω, rfl, p, hp, hbit⟩
    obtain_dep ⟨s, ns, _, _⟩ := zf_check_l M hZF (B := B) hb n
    exact (qval_mem_l O hZF hU hr).mpr
      ⟨s, p, (hn.2 s p).mpr ⟨(hU.proper p hp).1, n, nω, ns, hbit⟩, hp, hv n s ns⟩

omit hZF in
/-- 每个实际泛型都把不同行名解释为互异实数。 -/
theorem cr_name_ne_l (hZFC : M.Models ZFC)
    {ω κ X Y o l b B R : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M B R B) (hU : Generic_d M B R B U)
    (hω : M.IsOmega ω) (hb : U b)
    (hX : M.IsCartesianProduct (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) X κ ω)
    (hY : Pair_d M Y o l) (ol : o ≠ l)
    (hB : ∀ p, M.mem p B ↔ Fn_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {i j s t : M.Domain} (hi : M.mem i κ) (hj : M.mem j κ) (ij : i ≠ j)
    (hs : Cr_name_d M B b ω l i s) (ht : Cr_name_d M B b ω l j t)
    {x y : (extension_l M (ZFC.models_zf_l hZFC) B R B U).Domain}
    (sx : Qval_d M B R B U s x) (ty : Qval_d M B R B U t y) : x ≠ y := by
  let h := ZFC.models_zf_l hZFC
  obtain_dep ⟨e, hv, _, inj⟩ := check_map_l O h hU hb
  obtain_dep ⟨p, hp, n, a, c, nω, ha, hc, ao, cl⟩ := rows_split_l hZFC hU hω hX hY hB hR hi hj ij
  have ym : (extension_l M h B R B U).mem (e n) y :=
    (cr_name_val_l h O hU (hU.proper b hb).1 ht ty e hv).mpr ⟨n, nω, rfl, p, hp, c, hc, cl⟩
  intro eq
  obtain_dep ⟨m, _, en, q, hq, d, hd, dl⟩ := (cr_name_val_l h O hU (hU.proper b hb).1 hs sx e hv).mp (eq.symm ▸ ym)
  have mn := inj en
  subst m
  have ad := kpair_unique_l M h.1 hd ha
  subst a
  obtain_dep ⟨r, hr, rp, rq⟩ := hU.directed p q hp hq
  have lift {a x p} (ap : Entry_d M a x p) (rp : Entry_d M r p R) : Entry_d M a x r :=
    ap.elim fun t ⟨ht, tp⟩ => ⟨t, ht, ((hR r p).mp rp).2.2 t tp⟩
  exact ol (((hB r).mp (hU.proper r hr).1).1.1.2 d o l (lift ao rp) (lift dl rq))

end
end YesMetaZFC.Model.Forcing.Internal
