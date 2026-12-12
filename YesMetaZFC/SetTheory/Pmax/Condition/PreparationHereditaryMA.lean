import YesMetaZFC.Model.SetTheory.Internal.HereditaryKP
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryCollapse
import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # Martin 公理在实际遗传片段中的下传 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- 只用原 ω₁ 表达 MA：任务族附带向 ω₁ 的内部单射。 -/
set_predicate Co_ma_le_d / co_ma_le_m (ω κ) in M using I₀, (Extensional M) :=
  ⟪∀ P R D, (∃ p, p ∈ P) → cond_order_sat_l(P,R,P) → ccc_sat_l(ω,P,R,P) →
    Formula.satisfies_cardinalLessOrEqual_iff(D,κ) →
    (∀ S ∈ D, dense_set_sat_l(P,R,P,S)) →
    ∃ F, Poset_filter_d(P,R,P,F) ∧ (∀ S ∈ D, ∃ q ∈ F, q ∈ S)⟫

end

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- c.c.c. 的每个背景反链与所得滤子都是片段偏序的子集。
    片段内给出的任务计数单射在背景有效，故可直接调用背景 MA。 -/
theorem co_hchi_ma_l {χ H η : M.Domain} (lim : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (nh : Nonempty {x // M.mem x H}) (w κ : (rt_model_l H nh).Domain)
    (hw : M.IsOmega w.val) (wχ : M.mem w.val χ)
    (lt : ¬ M.CardinalLessOrEqual I η κ.val) (ma : Ma_d M I w.val η) :
    Formula.satisfies (⟨Fin.cases w (fun _ => κ),fun _ => w⟩ : Env (rt_model_l H nh) 2)
      (co_ma_le_m (.bound 0) (.bound 1)) := by
  let L := rt_model_l H nh
  have tr := ZF.h_transitive_l I Z hH
  have ext := rt_model_ext_l Z.1 tr nh
  let lift (A : L.Domain) (x : M.Domain) (h : M.mem x A.val) : L.Domain := ⟨x,tr A.val A.property x h⟩
  have pair x y (xH : M.mem x H) (yH : M.mem y H) : ∃ p, M.mem p H ∧ Pair_d M p x y := by
    obtain_dep ⟨T,μ,t,_,μχ,_,sz,h⟩ := mh_param_bound_l Z hw lim wχ hH
      (Fin.cases x (fun _ : Fin 1 => y)) (Fin.cases xH (fun _ => yH))
    obtain_dep ⟨p,hp⟩ := KP.exists_pair K x y
    exact ⟨p,(hH p).mpr (ZF.hmem_of_subset_l I Z lim t
      (fun q hq => ((hp q).mp hq).elim (fun e => e.symm ▸ h 0) (fun e => e.symm ▸ h 1)) μχ sz),hp⟩
  let J := rt_pair_l tr nh Z.1 pair
  let ρ : Env L 2 := ⟨Fin.cases w (fun _ => κ),fun _ => w⟩
  have entry (p q R : L.Domain) : Entry_d L p q R ↔ Entry_d M p.val q.val R.val := rt_entry_l tr nh Z.1 p q R
  have injection := rt_injection_l tr nh Z.1 (KP.exists_pair K) pair
  apply (co_ma_le_sat_l J ext ρ (.bound 0) (.bound 1)).mpr
  intro P R D ne order ccc small dense
  have orderM : Cond_order_d M P.val R.val P.val := by
    refine ⟨fun p hp => (entry ..).mp (order.refl (lift P p hp) hp), ?_, ?_⟩
    · intro p q r hp hq hr pq qr
      exact (entry ..).mp (order.trans (lift P p hp) (lift P q hq) (lift P r hr) hp hq hr
        ((entry ..).mpr pq) ((entry ..).mpr qr))
    · intro p hp hpP
      exact congrArg Subtype.val (order.zero (lift P p hp) hp ((entry ..).mpr hpP))
  have cccM : Ccc_d M I w.val P.val R.val P.val := by
    intro A ant
    have aH := ZF.h_subsets_l I Z lim hH P.property A (fun p hp => (ant.1 p hp).1)
    let A₀ : L.Domain := ⟨A,aH⟩
    have ant₀ : Antichain_d L P R P A₀ := by
      refine ⟨fun p hp => ⟨(ant.1 p.val hp).1,fun e => (ant.1 p.val hp).2 (congrArg Subtype.val e)⟩,?_⟩
      rintro p q hp hq ⟨r,hr,rq⟩
      exact Subtype.ext (ant.2 p.val q.val hp hq ⟨r.val,⟨hr.1,fun e => hr.2.1 (Subtype.ext e),
        (entry r p R).mp hr.2.2⟩,(entry r q R).mp rq⟩)
    obtain_dep ⟨f,hf⟩ := ccc A₀ ant₀
    exact ⟨f.val,(injection f A₀ w).mp hf⟩
  have denseM S (sD : M.mem S D.val) : Dense_set_d M P.val R.val P.val S := by
    let S₀ := lift D S sD
    obtain_dep ⟨sub,ds⟩ := dense S₀ sD
    refine ⟨fun p hp => ⟨(sub (lift S₀ p hp) hp).1,fun e => (sub (lift S₀ p hp) hp).2 (Subtype.ext e)⟩,?_⟩
    intro p hp pn
    obtain_dep ⟨q,hq,qS⟩ := ds (lift P p hp) hp (fun e => pn (congrArg Subtype.val e))
    exact ⟨q.val,⟨hq.1,fun e => hq.2.1 (Subtype.ext e),(entry ..).mp hq.2.2⟩,qS⟩
  obtain_dep ⟨p,hp⟩ := ne
  obtain ⟨fκ,hκ⟩ := small
  have enough : ¬ M.CardinalLessOrEqual I η D.val := fun ⟨h,hh⟩ =>
    lt (ZF.exists_compositionInjection Z I hh ((injection fκ D κ).mp hκ))
  obtain_dep ⟨F,f,hit⟩ := ma P.val R.val D.val ⟨p.val,hp⟩ orderM cccM
    enough denseM
  have fH := ZF.h_subsets_l I Z lim hH P.property F (fun p hp => (f.1 p hp).1)
  let F₀ : L.Domain := ⟨F,fH⟩
  refine ⟨F₀,⟨fun p hp => ⟨(f.1 p.val hp).1,fun e => (f.1 p.val hp).2 (congrArg Subtype.val e)⟩,?_,?_,?_⟩,?_⟩
  · obtain_dep ⟨q,hq⟩ := f.2.1
    exact ⟨lift F₀ q hq,hq⟩
  · intro p q hp hq pq
    exact f.2.2.1 p.val q.val hp hq ((entry ..).mp pq)
  · intro p q hp hq
    obtain_dep ⟨r,hr,rp,rq⟩ := f.2.2.2 p.val q.val hp hq
    exact ⟨lift F₀ r hr,hr,(entry ..).mpr rp,(entry ..).mpr rq⟩
  · intro S hS
    obtain_dep ⟨q,hq,qS⟩ := hit S.val hS
    exact ⟨lift F₀ q hq,hq,qS⟩

end YesMetaZFC.SetTheory.Pmax
