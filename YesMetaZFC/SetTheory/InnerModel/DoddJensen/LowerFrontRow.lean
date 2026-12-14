import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseDecodeBuild
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIndex

/-! # 以第一只遗漏鼠模型的排序数据截取初段

空集作为没有遗漏的标记。非空标记给出唯一上界，任意通过核验的生成表示
都在该界以下时，可由规范数据的最小性推出该鼠模型属于初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ ζ θ r F b B U A s z v E : M.Domain}
open Ideal

variable (e : Extensional M) in
set_predicate Dj_before_key_d / dj_before_key_m (E z a ρ q) in M using e :=
  ⟪(∀ i ∈ z, ⊥) ∨ ∃ c ∈ E, ∃ σ ∈ E, ∃ p ∈ E, rd_triple0_sat_l(z,c,σ,p) ∧ Dj_key_lt_d(a,ρ,q,c,σ,p)⟫

theoremₛ dj_before_key_delta_l {n} (E z a ρ q : Term n) : (dj_before_key_m E z a ρ q).IsDelta0 := by
  refine .disj (.forallMem _ .falsum) <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .conj (rd_triple0_delta_l ..) <| .disj (.mem ..) <| .conj (.atom ..) <| .disj (.mem ..) <| .conj (.atom ..) ?_
  exact .existsMem _ (.conj (.neg (.mem ..)) (.forallMem _ (.imp (.neg (.mem ..)) (.mem ..))))

variable (k : M.Models KP) in
set_predicate Dj_front_row_d / dj_front_row_m (ω θ r F z s E) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(E) ∧ s ∈ E ∧ ∃ a ∈ E, ∃ ρ ∈ E, ∃ q ∈ E,
    Dj_decode_d(ω,θ,r,F,E,a,ρ,q,s) ∧ Dj_before_key_d(E,z,a,ρ,q)⟫

theoremₛ dj_front_row_delta_l {n} (ω θ r F z s E : Term n) : (dj_front_row_m ω θ r F z s E).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (dj_decode_delta_l ..) (dj_before_key_delta_l ..))))))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ Dj_front_row_d.congr_l {G} (same : ∀ x, M.mem x E → (M.mem x F ↔ M.mem x G))
    (row : Dj_front_row_d k ω θ r F z s E) : Dj_front_row_d k ω θ r G z s E := by
  obtain_dep ⟨te, se, a, ae, ρ, re, q, qe, decode, before⟩ := row
  exact ⟨te, se, a, ae, ρ, re, q, qe, decode.congr_l Z (fun Y ye x hx => same x (te Y ye x hx)), before⟩

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω κ) (next : M.IsHartogsNumber I ζ κ) (zt : M.MemberSubset ζ θ)
  (level : Dj_high_level_d k κ θ F b B U) (strict : Dj_strict_d k ω θ F b)

include hw inf next zt level strict in
theoremₛ Dj_mouse_key_d.row_l (rt : M.mem r ζ) (zb : M.mem z B) (sb : M.mem s B)
    (short : Dj_short_d k ω r s) (key : Dj_mouse_key_d k ω θ F s v)
    (low : (∀ i, ¬ M.mem i z) ∨ Dj_tuple_lt_d v z) :
    ∃ E, M.mem E B ∧ Dj_front_row_d k ω θ r F z s E := by
  obtain_dep ⟨D, X, V, code, mouse, sm, a, ρ, q, tag, data⟩ := key
  have ab := strict (s := s) (a := a) ⟨v, ρ, q, ⟨D, X, V, code, mouse, sm, a, ρ, q, tag, data⟩, tag⟩
  obtain_dep ⟨E, eb, te, ze, se, ae, re, qe, record⟩ := data.record_l C hw inf next zt level rt short
    code mouse ab sb zb
  refine ⟨E, eb, te, se, a, ae, ρ, re, q, qe, record, ?_⟩
  rcases low with empty | lt
  · exact .inl empty
  · have keep := lt
    obtain_dep ⟨_, _, _, c, σ, p, _, hz, _⟩ := lt
    obtain ⟨ce, he, pe⟩ := rd_triple_mem_l hz te ze
    exact .inr ⟨c, ce, σ, he, p, pe, hz, (dj_tuple_lt_read_l tag hz).mp keep⟩

include hw level in
theoremₛ Dj_front_row_d.read_l (stage : Dj_compare_stage_d k ω θ F) (rr : M.IsOrdinal r) (rt : M.mem r θ)
    (eb : M.MemberSubset E B) (row)
    (upper : (∀ i, ¬ M.mem i z) ∨ Dj_key_tuple_d k ω z) :
    Dj_short_d k ω r s ∧ ∀ v, Dj_mouse_key_d k ω θ F s v → (∀ i, ¬ M.mem i z) ∨ Dj_tuple_lt_d v z := by
  obtain_dep ⟨_, _, a, _, ρ, _, q, _, record, test⟩ := row
  obtain_dep ⟨short, Y, V, oa, ly, cut, it, pt, fin, ord, orig⟩ :=
    record.sound_l Z hw stage.1 rr rt level eb
  refine ⟨short, ?_⟩
  intro v key
  rcases upper with empty | valid
  · exact .inl empty
  rcases test with empty | ⟨c, _, σ, _, p, _, tag, lt⟩
  · exact .inl empty
  obtain_dep ⟨w, tuple⟩ := pc_triple_exists_l k a ρ q
  have wz := (dj_tuple_lt_read_l tuple tag).mpr lt
  have good : Dj_key_tuple_d k ω w := ⟨a, ρ, q, tuple, oa, stage.2.1.isCardinal.1.mem pt, fin, ord⟩
  exact .inr ((orig.le_key_l C hw stage it oa ly cut pt fin ord key tuple).elim
    (fun eq => eq.symm ▸ wz) (fun vw => vw.trans_l Z good valid wz))

end YesMetaZFC.SetTheory.InnerModel
