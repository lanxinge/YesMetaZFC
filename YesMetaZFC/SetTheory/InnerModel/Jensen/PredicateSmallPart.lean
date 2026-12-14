import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighOrder

/-! # 高共尾度层中有小传递容器的部分

使用背景的大小作定义。在层内选取见证时，对每个容器附上进入 θ 以下
序数的单射。选择所得的 κ 小族取并仍是可用的传递容器。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ θ F b B H X : M.Domain}

def Ra_part_d (k : M.Models KP) (κ B H : M.Domain) : Prop :=
  ∀ x, M.mem x H ↔ M.mem x B ∧ ∃ T, M.mem T B ∧ M.TransitiveSet T ∧
    M.CardinalLessOrEqual (kp_pair_l k) T κ ∧ M.MemberSubset x T

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ ra_part_l (Z : M.Models ZF) (κ B : M.Domain) : ∃ H, Ra_part_d (ZF.modelsKP Z) κ B H := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ H, sep := ⟪x ∈ B |
    ∃ y ∈ B, Trans(y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(y, κ) ∧ x ⊆ y⟫ using I
  exact ⟨H, sep⟩

namespace Ra_part_d
variable (p : Ra_part_d k κ B H)
include p

theoremₛ trans_l (tr : M.TransitiveSet B) : M.TransitiveSet H := by
  intro x xh y yx
  obtain_dep ⟨xb, T, tb, tt, sm, sub⟩ := (p x).mp xh
  exact (p y).mpr ⟨tr x xb y yx, T, tb, tt, sm, tt y (sub y yx)⟩

theoremₛ size_l (xh : M.mem X H) : M.CardinalLessOrEqual I X κ := by
  obtain_dep ⟨_, T, _, _, ⟨_, g⟩, sub⟩ := (p X).mp xh
  obtainₛ _, f := ⟪X ↪ T⟫ using I via sub
  balance [ZF.exists_compositionInjection Z]

theoremₛ subset_l {Y} (xh) (yb : M.mem Y B) (sub : M.MemberSubset Y X) : M.mem Y H := by
  obtain_dep ⟨_, T, tb, tt, sm, xt⟩ := (p X).mp xh
  exact (p Y).mpr ⟨yb, T, tb, tt, sm, fun y hy => xt y (sub y hy)⟩

variable {ω : M.Domain} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ)
  (h : Ra_high_d k κ F b B)
include hw inf h

theoremₛ enclose_l (xh) :
    ∃ T, M.mem T B ∧ M.TransitiveSet T ∧ M.CardinalLessOrEqual I T κ ∧ M.mem X T := by
  obtain_dep ⟨xb, L, lb, tr, sm, sub⟩ := (p X).mp xh
  obtain_dep ⟨T, tb, add⟩ := rd_insert_closed_l k (ja_value_closed_l K h.limit.1 h.level).1 lb xb
  refine ⟨T, tb, ?_, ZF.infinite_insert_l I Z hw inf sm add, (add X).mpr (.inr rfl)⟩
  intro x xt y yx
  refine (add y).mpr (.inl ?_)
  exact ((add x).mp xt).elim (fun xl => tr x xl y yx) (fun eq => sub y (eq ▸ yx))

theoremₛ pair_l {x y} (xh : M.mem x H) (yh : M.mem y H) :
    ∃ z, M.mem z H ∧ ∀ u, M.mem u z ↔ u = x ∨ u = y := by
  obtain_dep ⟨T, tb, tt, tk, xt⟩ := p.enclose_l C hw inf h xh
  obtain_dep ⟨S, sb, ts, sk, ys⟩ := p.enclose_l C hw inf h yh
  have cl := (ja_value_closed_l K h.limit.1 h.level).1
  have xb := ((p x).mp xh).1
  obtain_dep ⟨z, zb, hz⟩ := cl.exists_l k .pair xb ((p y).mp yh).1 xb
  obtain_dep ⟨U, ub, un⟩ := cl.union_l k tb sb
  have tr : M.TransitiveSet U := fun a au c ca => (un c).mpr
    (((un a).mp au).imp (fun at' => tt a at' c ca) (fun as' => ts a as' c ca))
  refine ⟨z, (p z).mpr ⟨zb, U, ub, tr, ZF.infinite_union_two_l I Z hw inf tk sk un, ?_⟩, hz⟩
  intro u uz
  rcases (hz u).mp uz with rfl | rfl
  · exact (un u).mpr (.inl xt)
  · exact (un u).mpr (.inr ys)

theoremₛ collect_l (next : M.IsHartogsNumber I θ κ) (tb : M.mem θ B)
    (xb : M.mem X B) (sm : M.CardinalLessOrEqual I X κ)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) B)
    (total : ∀ x, M.mem x X → ∃ y, M.mem y H ∧ φ.toBinarySchema.denote ρ x y) :
    ∃ Y, M.mem Y H ∧ ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ φ.toBinarySchema.denote ρ x y := by
  have cl := (ja_value_closed_l K h.limit.1 h.level).1
  let e (i : Fin n) : Term (n+5) := .bound i.succ.succ.succ.succ.succ
  let ψ : BinarySchema (n+1) := ⟨closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, e]]
    Formula.existsMem .newest (.conj (Formula.isTransitive .newest) (.conj
      (ra_indexed_m (.bound 3) (.bound 1) .newest)
      (Formula.existsMem .newest (binary_pred_m φ.toBinarySchema e (.bound 3) .newest))))⟩
  have sat x v : ψ.denote (ρ.push θ) x v ↔ ∃ T, M.mem T v ∧ M.TransitiveSet T ∧
      Ra_indexed_d θ v T ∧ ∃ y, M.mem y T ∧ φ.toBinarySchema.denote ρ x y := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_isTransitive_iff, ra_indexed_sat_l k, binary_pred_sat_l]
    rfl
  obtain_dep ⟨E, eb, tr, cover⟩ := h.collect_l C inf.1.1 sm ψ (ρ.push θ) (by
    intro x hx
    obtain_dep ⟨y, yh, xy⟩ := total x hx
    obtain_dep ⟨T, tb, tt, tk, yt⟩ := p.enclose_l C hw inf h yh
    obtain_dep ⟨a, at', g, gb, index⟩ := h.index_l C inf.1.1 tb tk next
    obtain_dep ⟨v, vb, pair⟩ := cl.exists_l k .pair tb gb tb
    exact ⟨v, vb, (sat x v).mpr ⟨T, (pair T).mpr (.inl rfl), tt,
      ⟨a, at', g, (pair g).mpr (.inr rfl), index⟩, y, yt, xy⟩⟩)
  let η := (ρ.push θ).push E
  let χ : Delta0BinarySchema (n+2) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, e]]
      .conj (Formula.isTransitive (.bound 1)) (.conj (ra_indexed_m (.bound 3) (.bound 2) (.bound 1))
        (Formula.existsMem (.bound 1) (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))
    delta0 := deltaₛ .conj (Formula.isTransitive_delta0 _) (.conj (ra_indexed_delta_l ..)
      (.existsMem _ (φ.delta0.bind_l _))) }
  have test T x : χ.toBinarySchema.denote η T x ↔ M.TransitiveSet T ∧
      Ra_indexed_d θ E T ∧ ∃ y, M.mem y T ∧ φ.toBinarySchema.denote ρ x y := by
    simp only [schema_read, χ, Formula.satisfies_conj_iff, Formula.satisfies_isTransitive_iff,
      ra_indexed_sat_l k, Formula.satisfies_existsMem_iff, binary_pred_sat_l]
    rfl
  obtain_dep ⟨f, fb, fn, sel⟩ := ja_uniform_l Z h.limit.1 h.level xb eb χ η
    (Fin.cases eb (Fin.cases tb par)) (by
      intro x hx
      obtain_dep ⟨v, ve, ok⟩ := cover x hx
      obtain_dep ⟨T, tv, tt, ⟨a, at', g, gv, index⟩, hit⟩ := (sat x v).mp ok
      exact ⟨T, tr v ve T tv, (test T x).mpr ⟨tt, ⟨a, at', g, tr v ve g gv, index⟩, hit⟩⟩)
  obtain_dep ⟨S, sb, ran⟩ := cl.exists_l k .range fb fb fb
  have sk := ZF.range_size_l I Z inf.1.1 sm (fn0_function_l k fn) ran
  have family T (ts : M.mem T S) : M.TransitiveSet T ∧ M.CardinalLessOrEqual I T κ := by
    obtain_dep ⟨x, xt⟩ := (ran T).mp ts
    obtain ⟨tt, idx, _⟩ := (test T x).mp (sel x T xt)
    exact ⟨tt, idx.bound_l Z next⟩
  obtain_dep ⟨Y, yb, un⟩ := cl.exists_l k .union sb sb sb
  have ty : M.TransitiveSet Y := by
    intro y yy z zy
    obtain_dep ⟨T, ts, yt⟩ := (un y).mp yy
    exact (un z).mpr ⟨T, ts, (family T ts).1 y yt z zy⟩
  have yk := ZFC.infinite_union_l I C hw inf sk un (fun T ts => (family T ts).2)
  refine ⟨Y, (p Y).mpr ⟨yb, Y, yb, ty, yk, fun _ q => q⟩, ?_⟩
  intro x hx
  obtain_dep ⟨T, _, xt⟩ := fn.2.1 x hx
  exact ((test T x).mp (sel x T xt)).2.2.imp fun y hy => ⟨(un y).mpr ⟨T, (ran T).mpr ⟨x, xt⟩, hy.1⟩, hy.2⟩

/-- 成员逐个有小容器且本身大小有界时，收集可合成同一个小容器。 -/
theoremₛ family_l (next tb xb sm) (sub : M.MemberSubset X H) : M.mem X H := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq (.bound 1) .newest
    delta0 := deltaₛ .atom .. }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => X⟩
  have eq x y : φ.toBinarySchema.denote ρ x y ↔ x = y := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨Y, yh, all⟩ := p.collect_l C hw inf h next tb xb sm φ ρ (fun i => i.elim0)
    (fun x hx => ⟨x, sub x hx, (eq x x).mpr rfl⟩)
  apply p.subset_l C yh xb
  intro x hx
  obtain_dep ⟨y, hy, same⟩ := all x hx
  exact ((eq x y).mp same).symm ▸ hy

end Ra_part_d

end YesMetaZFC.SetTheory.InnerModel
