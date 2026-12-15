import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.MembershipInduction
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.Tactic.Witness.Let

/-! # 典范序数配对的枚举初段

按最大坐标优先的良序，较小对角点总在较大坐标的配对之前。
沿序数归纳，逆枚举的第 ξ 项只有不超过 ξ 的坐标。 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 比较两个全局码时，可在一个同时容纳二者的方块中读同一良序。 -/
theoremₛ oc_pair_order_l (Z : M.Models ZF) {a b x y i j p q}
    (kp : KPair_d M p a b) (kq : KPair_d M q x y)
    (left : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b i) (right : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) x y j) :
    M.mem i j ↔ M.CanonicalOrdinalPairLess (kp_pair_l (ZF.modelsKP Z)) p q := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have o := oc_pair_types_l I Z left
  have r := oc_pair_types_l I Z right
  obtain_dep ⟨s,os,as',bs⟩ := oc_bound_l Z o.1 o.2.1
  obtain_dep ⟨t,ot,xt,yt⟩ := oc_bound_l Z r.1 r.2.1
  obtain_dep ⟨v, ov, sv, tv⟩ := oc_bound_l Z os ot
  letₛ X := ⟪v × v⟫ using I
  obtain_dep ⟨R, hr, wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z I ov hX
  obtain_dep ⟨_, ⟨F, fn, _⟩, _⟩ := ZF.wellOrderType_existsUnique Z I wo
  have pX := (hX p).mpr ⟨a, ov.transitive s sv a as', b, ov.transitive s sv b bs, kp⟩
  have qX := (hX q).mpr ⟨x, ov.transitive t tv x xt, y, ov.transitive t tv y yt, kq⟩
  obtain_dep ⟨_, _, ku, hu⟩ := left
  obtain_dep ⟨_, _, kw, hw⟩ := right
  have pi := oc_at_function_l I Z ov hr fn pX (kpair_unique_l M Z.1 ku kp ▸ hu)
  have qj := oc_at_function_l I Z ov hr fn qX (kpair_unique_l M Z.1 kw kq ▸ hw)
  exact (fn.relation_iff_mem Z I wo pi qj).symm.trans
    ((hr.2.2 p q).trans ((and_iff_right pX).trans (and_iff_right qX)))

private theoremₛ oc_pair_diag_lt_l (Z) {a b c i d}
    (less : M.mem i a ∨ M.mem i b) (left : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) i i d)
    (right : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c) : M.mem d c := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have ty := oc_pair_types_l I Z right
  obtain_dep ⟨t, ot, aT, bT⟩ := oc_bound_l Z ty.1 ty.2.1
  obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ot aT bT
  let om := ot.mem (hm.mem aT bT)
  have im := less.elim
    (fun h => hm.left_mem_or_eq.elim (fun am => om.transitive a am i h) (fun eq => eq ▸ h))
    (fun h => hm.right_mem_or_eq.elim (fun bm => om.transitive b bm i h) (fun eq => eq ▸ h))
  obtain_dep ⟨p, kp⟩ := I.total i i
  obtain_dep ⟨q, kq⟩ := I.total a b
  exact (oc_pair_order_l Z kp kq left right).mpr ⟨i, i, a, b, i, m, kp, kq, .inl ⟨rfl, .inl rfl⟩, hm, .inl im⟩

section
variable (k : M.Models KP)
private set_predicate Oc_diag_dom_d / oc_diag_dom_m (i) bound in M using k, k.1, (kp_pair_l k) :=
  ⟪KP.ord0_sat_l(i) → ∀ j, Oc_pair_d(i, i, j) → i ⊆ j⟫
end

/-- 全部序数上的配对码都支配两个坐标。 -/
theoremₛ oc_pair_coord_l (Z) {a b c}
    (code : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c) : M.MemberSubset a c ∧ M.MemberSubset b c := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 0 := ⟨closedₛ oc_diag_dom_m⟩
  let η : Env M 0 := ⟨Fin.elim0, fun _ => c⟩
  have sat i : φ.denote η i ↔ Oc_diag_dom_d k i := readₛ (oc_diag_dom_sat_l k _)
  have sub := ZF.mem_ind_l M Z I φ η fun i ih => (sat i).mpr fun oi j code x xi => by
    obtain_dep ⟨d, xd⟩ := oc_pair_exists_l I Z (oi.mem xi) (oi.mem xi)
    exact ordinal_down_l k (oi.mem xi) (oc_pair_types_l I Z code).2.2
      ((sat x).mp (ih x xi) (oi.mem xi) d xd) (oc_pair_diag_lt_l Z (.inl xi) xd code)
  have oc := oc_pair_types_l I Z code
  have coord x (ox : M.IsOrdinal x) (lt : M.mem x a ∨ M.mem x b) : M.mem x c := by
    obtain_dep ⟨d, xd⟩ := oc_pair_exists_l I Z ox ox
    exact ordinal_down_l k ox oc.2.2 ((sat x).mp (sub x) ox d xd) (oc_pair_diag_lt_l Z lt xd code)
  exact ⟨fun x hx => coord x (oc.1.mem hx) (.inl hx), fun x hx => coord x (oc.2.1.mem hx) (.inr hx)⟩

variable (k : M.Models KP) in
set_predicate Oc_en_d / oc_en_m (δ G) in M using k,k.1,(kp_pair_l k) :=
  ⟪∀ p, p ∈ G ↔ ∃ i ∈ δ, ∃ q a b, kpair0_sat_l(p,i,q) ∧ kpair0_sat_l(q,a,b) ∧ Oc_pair_d(a,b,i)⟫

/-- 任意序数长度的配对枚举由同一个方块的逆坍塌截取。 -/
theoremₛ oc_en_exists_l (Z) {δ} (od : M.IsOrdinal δ) :
    ∃ G, Oc_en_d (ZF.modelsKP Z) δ G ∧ ∀ i, M.mem i δ → ∃ p, Rd_entry_d i p G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨c,hc⟩ := oc_pair_exists_l I Z od od
  obtain_dep ⟨t,X,η,F,p,cert,tag,hp,pc⟩ := oc_pair_square_l Z hc
  obtain_dep ⟨R,hr,collapse,_⟩ := cert.collapse_l Z
  have fn := fn0_function_l k cert.2.2.2.1
  have bij : M.IsSetBijectionFromTo I F X η :=
    ⟨⟨fn,collapse.isSetInjective Z I (hr.isSetCodedWellOrder Z cert.1)⟩,cert.2.2.2.2.1⟩
  obtain_dep ⟨B, hB, eB⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  letₛ G := ⟪B ↾ δ⟫ using I with cut
  have sub i (id : M.mem i δ) : M.mem i η :=
    cert.2.2.1.transitive c (fn.output_mem_of_pairMember pc) i ((oc_pair_coord_l Z hc).1 i id)
  refine ⟨G, fun w => ⟨fun wG => ?_, fun ⟨i, id, q, a, b, iw, ab, code⟩ => ?_⟩,
    fun i id => (hB.1.1.2.2 i (sub i id)).imp (fun p h => (cut.2 i p).mpr ⟨id, h.2⟩)⟩
  · obtain_dep ⟨i, q, iw⟩ := cut.1 w wG
    obtain_dep ⟨id, qF⟩ := (cut.2 i q).mp ⟨w, iw, wG⟩
    have qi := (eB i q).mp qF
    have qX := fn.input_mem_of_pairMember qi
    obtain_dep ⟨a, _, b, _, h⟩ := cert.2.1.1 q qX
    exact ⟨i, id, q, a, b, iw, h, ((cert.codes_l Z a b i).mpr ⟨q, qX, h, qi⟩).1⟩
  · obtain_dep ⟨_, _, tag', qi⟩ := (cert.codes_l Z a b i).mp ⟨code, sub i id⟩
    obtain_dep ⟨w', w'i, w'G⟩ := (cut.2 i q).mpr ⟨id, (eB i q).mpr (kpair_unique_l M Z.1 tag' ab ▸ qi)⟩
    exact kpair_unique_l M Z.1 w'i iw ▸ w'G

variable (k : M.Models KP) in
set_predicate Oc_ep_d / oc_ep_m (δ X U G) in M using k,k.1 :=
  ⟪KP.ord0_sat_l(δ) ∧ Oc_grid_d(δ,X) ∧ U ⊆ X ∧ Fn0_d(δ,U,G) ∧
    (∀ p ∈ U, ∃ i ∈ δ, rd_entry0_sat_l(i,p,G)) ∧
    (∀ p ∈ U, ∀ q ∈ X, Oc_less_d(δ,q,p) → q ∈ U) ∧
    (∀ i ∈ δ, ∀ j ∈ δ, ∀ p ∈ U, ∀ q ∈ U, rd_entry0_sat_l(i,p,G) → rd_entry0_sat_l(j,q,G) →
      (i ∈ j ↔ Oc_less_d(δ,p,q)))⟫

theoremₛ oc_ep_delta_l {n} (δ X U G : Term n) : (oc_ep_m δ X U G).IsDelta0 :=
  .conj (KP.ord0_delta_l _) <| .conj (oc_grid_delta_l ..) <| .conj (.atom ..) <| .conj (fn0_delta_l ..) <|
    .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) <|
    .conj (.forallMem _ (.forallMem _ (.imp (oc_less_delta_l ..) (.mem ..))))
      (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (oc_less_delta_l ..))))))))

private theoremₛ oc_less_of_order (Z : M.Models ZF) {δ X R p q}
    (hX : Oc_grid_d δ X) (hr : M.IsCanonicalOrdinalPairOrder (kp_pair_l (ZF.modelsKP Z)) R X δ)
    (hp : M.mem p X) (hq : M.mem q X) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) p q R ↔ Oc_less_d δ p q :=
  ((hr.2.2 p q).trans ((and_iff_right hp).trans (and_iff_right hq))).trans
    (oc_less_read_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) hX hp hq).symm

/-- 有界证书的值域是方块的初段。反转图后，前驱公式给出的值就是原规范码。 -/
theoremₛ Oc_ep_d.sound_l (Z) {δ X U G} (cert : Oc_ep_d δ X U G) :
    Oc_en_d (ZF.modelsKP Z) δ G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨od, hX, sub, fn, onto, initial, order⟩ := cert
  obtain_dep ⟨R, hr, wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z I od ((oc_grid_read_l Z.1 (KP.exists_pair k)).mp hX)
  have f := fn0_function_l k fn
  have equiv {i j p q} (ip : Rd_entry_d i p G) (jq : Rd_entry_d j q G) : M.mem i j ↔ Rd_entry_d p q R :=
    let ip' := fn.bound_l ip; let jq' := fn.bound_l jq
    (order i ip'.1 j jq'.1 p ip'.2 q jq'.2 ip jq).trans (oc_less_of_order Z hX hr (sub p ip'.2) (sub q jq'.2)).symm
  have inj : M.IsSetInjectionFromTo I G δ U := ⟨f, fun i j p ip jp =>
    (KP.ordinal_trichotomy_l k (od.mem (fn.bound_l ip).1) (od.mem (fn.bound_l jp).1)).elim id
      (fun h => h.elim (fun lt => (wo.linear.2.1.1 p (sub p (fn.bound_l ip).2) ((equiv ip jp).mp lt)).elim)
        (fun lt => (wo.linear.2.1.1 p (sub p (fn.bound_l ip).2) ((equiv jp ip).mp lt)).elim))⟩
  obtain_dep ⟨F, inv, back⟩ := ZF.exists_inverseBijectionWithPairs Z I ⟨inj, onto⟩
  have col : M.IsWellOrderCollapseFunction I F R X U :=
    ⟨inv.1.1.1, inv.1.1.2.1, ⟨sub, fun p hp q hq qp => initial p hp q hq ((oc_less_of_order Z hX hr hq (sub p hp)).mp qp)⟩,
      fun p _ i pi x => ⟨fun xi =>
        let ⟨q, hq, xq⟩ := f.2.2 x (od.transitive i (inv.1.1.output_mem_of_pairMember pi) x xi)
        ⟨q, hq, (equiv xq ((back p i).mp pi)).mp xi, (back q x).mpr xq⟩,
        fun ⟨q, _, qp, qx⟩ => (equiv ((back q x).mp qx) ((back p i).mp pi)).mpr qp⟩⟩
  have known {i p a b} (ip : Rd_entry_d i p G) (kp : KPair_d M p a b) : Oc_pair_d I a b i :=
    ⟨δ, p, kp, od, X, R, hr, sub p (fn.bound_l ip).2,
      col.collapseValue_of_pairMember Z I wo (fn.bound_l ip).2 ((back p i).mpr ip)⟩
  refine fun w => ⟨fun wg => ?_, fun ⟨i, hi, p, a, b, kw, kp, code⟩ => ?_⟩
  · obtain_dep ⟨i, p, kw⟩ := f.1.1 w wg
    have ip : Rd_entry_d i p G := ⟨w, kw, wg⟩
    obtain_dep ⟨a, _, b, _, kp⟩ := hX.1 p (sub p (fn.bound_l ip).2)
    exact ⟨i, (fn.bound_l ip).1, p, a, b, kw, kp, known ip kp⟩
  · obtain_dep ⟨q, hq, iq⟩ := f.2.2 i hi
    obtain_dep ⟨_, _, _, _, kq⟩ := hX.1 q (sub q hq)
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I Z (known iq kq) code
    obtain_dep ⟨w', kw', wg⟩ := (kpair_unique_l M Z.1 kq kp ▸ iq : Rd_entry_d i p G)
    exact kpair_unique_l M Z.1 kw' kw ▸ wg

theoremₛ Oc_en_d.entry_l (k : M.Models KP) {δ G} (h : Oc_en_d k δ G) (i p : M.Domain) :
    Rd_entry_d i p G ↔ M.mem i δ ∧ ∃ a b, KPair_d M p a b ∧ Oc_pair_d (kp_pair_l k) a b i :=
  ⟨fun ⟨w, kw, wg⟩ =>
    let ⟨_, jδ, _, a, b, kq, kp, code⟩ := (h w).mp wg
    let ⟨ea, eb⟩ := kpair_injective_l M kq kw; ea ▸ eb ▸ ⟨jδ, a, b, kp, code⟩,
   fun ⟨hi, a, b, kp, code⟩ =>
    let ⟨w, kw⟩ := (kp_pair_l k).total i p; ⟨w, kw, (h w).mpr ⟨i, hi, p, a, b, kw, kp, code⟩⟩⟩

/-- 枚举初段在任一包含其值的集合上给出实际单射。 -/
theoremₛ Oc_en_d.injection_l (Z) {δ U G} (od)
    (h : Oc_en_d (ZF.modelsKP Z) δ G) (inside : ∀ i p, Rd_entry_d i p G → M.mem p U) :
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G δ U := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨G', hg', total⟩ := oc_en_exists_l Z od
  obtain_dep rfl := (Z.1.eq_of_same_members G' G fun x => (hg' x).trans (h x).symm).symm
  have r : M.IsSetRelation I G := fun w hw =>
    let ⟨i, _, q, _, _, iw, _⟩ := (h w).mp hw; ⟨i, q, iw⟩
  refine ⟨⟨⟨r, fun i p q ip iq => ?_⟩, fun i => ⟨total i, fun ⟨p, ip⟩ => ((h.entry_l k i p).mp ip).1⟩,
    fun i hi => (total i hi).imp fun p ip => ⟨inside i p ip, ip⟩⟩, fun i j p ip jp => ?_⟩
  · obtain_dep ⟨_, _, _, kp, c⟩ := (h.entry_l k i p).mp ip
    obtain_dep ⟨_, _, _, kq, d⟩ := (h.entry_l k i q).mp iq
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l I Z c d
    exact kpair_unique_l M Z.1 kp kq
  · obtain_dep ⟨_, _, _, kp, c⟩ := (h.entry_l k i p).mp ip
    obtain_dep ⟨_, _, _, kq, d⟩ := (h.entry_l k j p).mp jp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M kp kq
    exact oc_pair_unique_l I Z c d

/-- 规范初段的有界核验只需其值域和定义域的平方。 -/
theoremₛ Oc_en_d.complete_l (Z) {δ X U G} (od)
    (hX : Oc_grid_d δ X) (h)
    (range : ∀ p, M.mem p U ↔ ∃ i, Rd_entry_d i p G) : Oc_ep_d δ X U G := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have f := (h.injection_l Z od (fun i p ip => (range p).mpr ⟨i, ip⟩)).1
  have sub p (hp : M.mem p U) : M.mem p X := by
    obtain_dep ⟨i, ip⟩ := (range p).mp hp
    obtain_dep ⟨hi, a, b, kp, code⟩ := (h.entry_l k i p).mp ip
    have co := oc_pair_types_l I Z code
    have le := oc_pair_coord_l Z code
    exact ((oc_grid_read_l Z.1 (KP.exists_pair k)).mp hX p).mpr
      ⟨a, ordinal_down_l k co.1 od le.1 hi, b, ordinal_down_l k co.2.1 od le.2 hi, kp⟩
  obtain_dep ⟨η, F, sq⟩ := oc_square_exists_l Z od ((oc_grid_read_l Z.1 (KP.exists_pair k)).mp hX)
  obtain_dep ⟨R, hr, col, _⟩ := sq.collapse_l Z
  have row {p} (hp : M.mem p X) : ∃ i a b, KPair_d M p a b ∧ Rd_entry_d p i F ∧ Oc_pair_d I a b i := by
    obtain_dep ⟨i, pi⟩ := (col.2.1 p).mp hp
    obtain_dep ⟨a, _, b, _, kp⟩ := hX.1 p hp
    exact ⟨i, a, b, kp, pi, ((sq.codes_l Z a b i).mpr ⟨p, hp, kp, pi⟩).1⟩
  have copy {i p} (ip : Rd_entry_d i p G) : Rd_entry_d p i F := by
    obtain_dep ⟨_, a, b, kp, code⟩ := (h.entry_l k i p).mp ip
    obtain_dep ⟨j, _, _, kq, pj, code'⟩ := row (sub p (f.output_mem_of_pairMember ip))
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M kp kq
    exact oc_pair_unique_l I Z code' code ▸ pj
  have order {p q i j} (hp : M.mem p X) (hq : M.mem q X)
      (pi : Rd_entry_d p i F) (qj : Rd_entry_d q j F) : M.mem i j ↔ Oc_less_d δ p q :=
    (col.relation_iff_mem Z I (hr.isSetCodedWellOrder Z od) pi qj).symm.trans (oc_less_of_order Z hX hr hp hq)
  refine ⟨od, hX, sub, fn0_of_function_l k f,
    fun p hp => ((range p).mp hp).imp fun i ip => ⟨f.input_mem_of_pairMember ip, ip⟩,
    fun p hp q hq lt => ?_, fun _ _ _ _ p hp q hq ip jq => order (sub p hp) (sub q hq) (copy ip) (copy jq)⟩
  obtain_dep ⟨i, ip⟩ := (range p).mp hp
  obtain_dep ⟨j, a, b, kq, qj, code⟩ := row hq
  have jδ := od.transitive i (f.input_mem_of_pairMember ip) j ((order hq (sub p hp) qj (copy ip)).mpr lt)
  exact (range q).mpr ⟨j, (h.entry_l k j q).mpr ⟨jδ, a, b, kq, code⟩⟩

end YesMetaZFC.SetTheory
