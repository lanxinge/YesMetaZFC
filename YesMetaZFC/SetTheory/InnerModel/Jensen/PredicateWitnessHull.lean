import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity

/-! # 能选取非空成员的 rudimentary 闭集

闭集不必传递。若每个元素已有传递容器，并且每个非空元素有成员留在闭集内，
则在任一容器上可用参数分离得到 Tarski–Vaught 判据。坍塌的逆图保持所有有界式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {H B F j a x : M.Domain}

structure Rd_witnessed_d (H : M.Domain) : Prop where
  closed : Rd_closed_d H
  hit : ∀ x, M.mem x H → (∃ z, M.mem z x) → ∃ z, M.mem z H ∧ M.mem z x
  enclose : ∀ x, M.mem x H → ∃ T, M.mem T H ∧ M.TransitiveSet T ∧ M.mem x T

namespace Rd_witnessed_d
variable (k : M.Models KP) (h : Rd_witnessed_d H)
local_alias "I" => kp_pair_l k
include k h

theoremₛ ext_l : Mc_ext_d H := by
  have sub {A B} (ah : M.mem A H) (bh : M.mem B H)
      (imp : ∀ x, M.mem x H → M.mem x A → M.mem x B) : M.MemberSubset A B := by
    obtain_dep ⟨D,dh,d⟩ := h.closed.exists_l k .diff ah bh ah
    intro x xa
    apply Classical.byContradiction
    intro xb
    obtain_dep ⟨y,yh,yd⟩ := h.hit D dh ⟨x,(d x).mpr ⟨xa,xb⟩⟩
    exact ((d y).mp yd).2 (imp y yh ((d y).mp yd).1)
  exact fun A ah B bh same => k.1.eq_of_same_members A B fun x =>
    ⟨sub ah bh (fun y hy => (same y hy).mp) x,sub bh ah (fun y hy => (same y hy).mpr) x⟩

/-- 对任一传递界，逆坍塌在该界上是全初等的。 -/
theoremₛ local_l {U V} (tr : M.TransitiveSet B) (iso : Mc_iso_d H B F)
    (inv : ∀ b y, Rd_entry_d b y j ↔ Rd_entry_d y b F)
    (uv : Rd_entry_d U V j) (tv : M.TransitiveSet V)
    (d : {u // M.mem u U}) (e : {v // M.mem v V}) (de : Rd_entry_d d.val e.val j)
    {n} (φ : Formula 1 n) (cp : φ.FreeClosed) (ρ : Env (rt_model_l U ⟨d⟩) n)
    (σ : Env (rt_model_l V ⟨e⟩) n) (par : ∀ i, Rd_entry_d (ρ.bound i).val (σ.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  let E (x : (rt_model_l U ⟨d⟩).Domain) (y : (rt_model_l V ⟨e⟩).Domain) := Rd_entry_d x.val y.val j
  have vu := (inv U V).mp uv
  obtain ⟨vh,ub⟩ := iso.function.bound_l vu
  have eh := (iso.function.bound_l ((inv _ _).mp de)).1
  apply pc_tarski_l E ?_ ?_ ?_ φ cp ρ σ par
  · intro x
    obtain_dep ⟨y,yx⟩ := iso.onto x.val (tr U ub x.val x.property)
    exact ⟨⟨y,(iso.member _ _ _ _ yx vu).mpr x.property⟩,(inv _ _).mpr yx⟩
  · exact fun {_ _ _ _} xa yb => (iso.member _ _ _ _ ((inv _ _).mp xa) ((inv _ _).mp yb)).symm
  · intro m p η ξ pairs ex
    obtain_dep ⟨T,th,t⟩ := rt_definable_params_l k h.closed vh tv e eh p ξ
      (fun i => (iso.function.bound_l ((inv _ _).mp (pairs i))).1)
    obtain_dep ⟨b,hb⟩ := ex
    obtain_dep ⟨y,yh,yt⟩ := h.hit T th ⟨b.val,(t b.val).mpr ⟨b.property,hb⟩⟩
    obtain_dep ⟨v,ok⟩ := (t y).mp yt
    obtain_dep ⟨x,_,yx⟩ := iso.function.2.1 y yh
    exact ⟨⟨x,(iso.member _ _ _ _ yx vu).mp v⟩,⟨y,v⟩,(inv _ _).mpr yx,ok⟩

/-- 把全体参数装进一个传递界，局部初等性即给出外部 Δ₀ 真值的保持。 -/
theoremₛ delta_l (ne : ∃ x, M.mem x H) (tr : M.TransitiveSet B) (iso : Mc_iso_d H B F)
    (bij : M.IsSetBijectionFromTo I j B H)
    (inv : ∀ b y, Rd_entry_d b y j ↔ Rd_entry_d y b F) : Ra_delta_map_d k B H j := by
  refine ⟨bij.1,?_⟩
  intro n φ dp cp ρ σ par
  obtain_dep ⟨x,xh⟩ := ne
  obtain_dep ⟨T,th,tt,xt⟩ := h.enclose x xh
  obtain_dep ⟨V,vh,tv,tv',all⟩ := rd_finite_enclosed_l k h.closed th tt (List.ofFn σ.bound) (by
    intro y hy
    obtain_dep ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact h.enclose _ (bij.1.1.output_mem_of_pairMember (par i)))
  obtain_dep ⟨U,ub,vu⟩ := iso.function.2.1 V vh
  obtain_dep ⟨a,_,xa⟩ := iso.function.2.1 x xh
  have xv := tv' x xt
  have tu : M.TransitiveSet U := by
    intro b bu c cb
    have bb := tr U ub b bu
    obtain_dep ⟨y,yb⟩ := iso.onto _ bb
    obtain_dep ⟨z,zc⟩ := iso.onto _ (tr b bb c cb)
    exact (iso.member _ _ _ _ zc vu).mp (tv y ((iso.member _ _ _ _ yb vu).mpr bu)
      z ((iso.member _ _ _ _ zc yb).mpr cb))
  let d : {z // M.mem z U} := ⟨a,(iso.member _ _ _ _ xa vu).mp xv⟩
  let e : {z // M.mem z V} := ⟨x,xv⟩
  have inside i := all (σ.bound i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let r : Env (rt_model_l U ⟨d⟩) n :=
    ⟨fun i => ⟨ρ.bound i,(iso.member _ _ _ _ ((inv _ _).mp (par i)) vu).mp (inside i)⟩,fun _ => d⟩
  let s : Env (rt_model_l V ⟨e⟩) n := ⟨fun i => ⟨σ.bound i,inside i⟩,fun _ => e⟩
  have same := h.local_l k tr iso inv ((inv _ _).mpr vu) tv d e ((inv _ _).mpr xa) φ cp r s par
  have image := (rt_model_delta_l tu _ dp r).symm.trans (same.trans (rt_model_delta_l tv _ dp s))
  exact (Formula.closed_env_l φ cp (ρ := ρ) (η := image_env_l Subtype.val r) rfl).trans
    (image.trans (Formula.closed_env_l φ cp (ρ := image_env_l Subtype.val s) (η := σ) rfl))

end Rd_witnessed_d
end YesMetaZFC.SetTheory.InnerModel
