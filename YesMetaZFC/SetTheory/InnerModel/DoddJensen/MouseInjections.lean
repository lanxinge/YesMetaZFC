import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseRelation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstMouse
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverRegular

/-! # 首个遗漏临界点的像在低部中仍正则

若像在低部被压缩或有短共尾映射，先将映射凝聚进生成界受限的鼠模型，
再反射该存在命题。比较把原像中的注入图放进遗漏模型，违反临界点的正则性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω τ P B j t S η d D X U β : M.Domain} {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)

variable (l : M.Models KP) in
set_predicate Dj_reduce_card_d / dj_reduce_card_m (β a f) in M using l, l.1, (kp_pair_l l) :=
  ⟪Formula.satisfies_isInjectionFromTo_iff(f,β,a) ∨ Fn0_d(a,β,f) ∧ Dj_unbound_d(a,β,f)⟫

variable (l : M.Models KP) in
set_predicate Dj_compress_d / dj_compress_m (P β) in M using l, l.1, (kp_pair_l l) :=
  ⟪∃ s ∈ P, ∃ E Y V f, Rd_triple_d(s,E,Y,V) ∧ β ∈ E ∧ f ∈ Y ∧
    ∃ a ∈ β, Dj_reduce_card_d(β,a,f)⟫

/-- 低部正则性只测试确实在某个可迭代前鼠模型低部中的函数。 -/
def Dj_lower_regular_d (l : M.Models KP) (β : M.Domain) : Prop :=
  M.IsLimitOrdinal β ∧ ∀ a, M.mem a β → ∀ f, Dj_lower_d l f → ¬ Dj_reduce_card_d l β a f

theoremₛ Dj_reduce_card_d.graph_l {a f Q} (ob : M.IsOrdinal β)
    (ab : M.mem a β) (sq : M.IsCartesianProduct I Q β β)
    (bad : Dj_reduce_card_d k β a f) : M.MemberSubset f Q := by
  have pair {x y} (fn : M.IsSetFunctionFromTo I f x y)
      (xb : M.MemberSubset x β) (yb : M.MemberSubset y β) : M.MemberSubset f Q := by
    intro z zf
    obtain_dep ⟨i, r, tag⟩ := fn.1.1 z zf
    have ir : Rd_entry_d i r f := ⟨z, tag, zf⟩
    exact (sq z).mpr ⟨i, xb _ (fn.input_mem_of_pairMember ir), r, yb _ (fn.output_mem_of_pairMember ir), tag⟩
  have sub := ob.transitive a ab
  exact bad.elim (fun inj => pair inj.1 (fun _ h => h) sub)
    (fun cof => pair (fn0_function_l k cof.1) sub (fun _ h => h))

include hw in
theoremₛ dj_compress_l {a f} (it : Dj_iterable_d k D X U)
    (lim : M.IsLimitOrdinal τ) (basis : Dj_basis_d k ω τ P) (bt : M.mem β τ) (ab)
    (low : Dj_lower_d k f) (inj : Dj_reduce_card_d k β a f) : Dj_compress_d k P β := by
  obtain_dep ⟨E, Y, V, T, m, rank, fy, ft⟩ := (dj_lower_iff_l Z it).mp low
  obtain_dep ⟨_, H, W, _, _, high, _, p, _⟩ := dj_compare_l Z (lim.1.mem bt) m m
  have fh := (p.low_rank_l Z (.inr rfl) rank f ft).mp fy
  obtainₛ Q, sq := ⟪β ×ₖ β⟫
  have sub := inj.graph_l Z (lim.1.mem bt) ab sq
  obtain_dep ⟨s, e, L, A, short, code, be, fl⟩ :=
    (p.iterable_l Z m).relation_mouse_l Z hw high lim bt sq sub fh
  exact ⟨s, (basis s).mpr short, e, L, A, f, code, be, fl, a, ab, inj⟩

variable (h : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
include hw h

theoremₛ dj_compress_pull_l
    (mem : (⟨2, dj_compress_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (sp : Rd_entry_d S P j) (db : Rd_entry_d D β j) (low : Dj_compress_d k P β) :
    Dj_compress_d k S D := by
  let a : N.Domain := ⟨S, h.src_l sp⟩
  let b : N.Domain := ⟨D, h.src_l db⟩
  let ρ : Env N 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  let ξ : Env M 2 := ⟨Fin.cases P (fun _ => β), fun _ => P⟩
  have eq := h.sat_l Z hw mem ρ ξ (Fin.cases sp (fun _ => db))
  have p : Dj_compress_d l a b := (dj_compress_sat_l l ρ .newest (.bound 1)).mp
    (eq.mpr ((dj_compress_sat_l k ξ .newest (.bound 1)).mpr low))
  obtain_dep ⟨s, ss, E, Y, V, f, code, be, fy, i, ib, bad⟩ := p
  refine ⟨s.val, ss, E.val, Y.val, V.val, f.val, rt_triple_image_l h.trans h.ne_l code, be, fy, i.val, ib,
    ?_⟩
  have full := rt_model_full_l h.trans h.ne_l
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ p => Subtype.ext p
  rcases bad with inj | ⟨fn, cof⟩
  · exact .inl (KP.kp_injection_image_l l k Subtype.val ei full inj)
  have g := KP.kp_function_from_to_image_l l k Subtype.val ei full (fn0_function_l l fn)
  refine .inr ⟨fn0_of_function_l k g, ?_⟩
  intro x xd
  obtain_dep ⟨u, ui, v, vb, uv, xv⟩ := cof ⟨x, h.trans D b.property x xd⟩ xd
  exact ⟨u.val, ui, v.val, vb, KP.kp_edge_image_l l k Subtype.val ei full uv, xv⟩

theoremₛ Dj_first_d.lower_regular_l
    (mem lim basis bt sp db) (first : Dj_first_d k ω d S t)
    (tc : Rd_triple_d t D X U) (mouse : Dj_mouse1_d k ω D X U) : Dj_lower_regular_d k β := by
  refine ⟨(h.limit_l Z hw db).mp (mouse.2.1.stage_l Z).limit_l, ?_⟩
  intro a ab f low inj
  have bad := dj_compress_l Z hw mouse.2.1 lim basis bt ab low inj
  obtain_dep ⟨s, ss, E, Y, V, g, sc, de, gy, i, id', fi⟩ := dj_compress_pull_l Z hw h mem sp db bad
  have st := mouse.2.1.stage_l Z
  obtainₛ Q, sq := ⟪D ×ₖ D⟫
  have sub := fi.graph_l Z st.ordinal id' sq
  have gx := (first.2.2.1 s ss).height_l.relation_l Z sc tc de sq sub gy
  rcases fi with inj | ⟨fn, cof⟩
  · exact st.no_injection_l Z id' gx inj
  obtain_dep ⟨z, zd, bound⟩ := st.bounded_l Z id' gx fn
  obtain_dep ⟨x, _, y, yd, xy, zy⟩ := cof z zd
  exact KP.mem_irrefl_d k z ((st.ordinal.mem zd).transitive y (bound x y xy) z zy)

end YesMetaZFC.SetTheory.InnerModel
