import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCode
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram

/-! # 单测度迭代图的添列

后继复合列和极限投影列均以同一方式添入旧图。旧模型与旧箭头按原条目保留，
新对角线取恒等，测度序数列与全部新入腿交换。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

structure Dj_column_d (I : kpair_convention_l.Interpretation M) (α Q G K b Y d S P : M.Domain)
    (target : Smdl_d I d Y S) : Prop where
  function : M.IsSetFunction I P
  domain : M.IsDomainOf I α P
  arrows : ∀ i f c X A R, Rd_entry_d i f P → Rd_entry_d i c Q →
    ∀ s : Spred_d I c X A R, Spred_s1map_d I c R d S f s.1 target
  commute : ∀ i j f u v, It_map_d G i j f → Rd_entry_d i u P → Rd_entry_d j v P →
    ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z v → Rd_entry_d x z u
  critical : ∀ i a f, Rd_entry_d i a K → Rd_entry_d i f P → Rd_entry_d a b f

theorem dj_linear_order_read_l (k : M.Models KP) {α L i j : M.Domain} (h : It_order_d α L)
    (linear : ∀ i j, M.mem i α → M.mem j α → Rd_entry_d i j L ∨ Rd_entry_d j i L) :
    Rd_entry_d i j L ↔ M.mem i α ∧ M.mem j α ∧ (i = j ∨ M.mem i j) := by
  refine ⟨fun ij => ⟨(h.bound i j ij).1, (h.bound i j ij).2, h.forward i j ij⟩, ?_⟩
  rintro ⟨hi, hj, rfl | ij⟩
  · exact h.refl i hi
  · rcases linear i j hi hj with ij' | ji
    · exact ij'
    · rcases h.forward j i ji with rfl | ji'
      · exact (KP.mem_irrefl_d k _ ij).elim
      · exact (KP.mem_irrefl_d k _ ((h.ordinal.mem hi).transitive j ji' i ij)).elim

theorem dj_diagram_order_l {I : kpair_convention_l.Interpretation M} (k : M.Models KP) {α L Q G K i j : M.Domain}
    (a : Dj_lim_diagram_d I α L Q G K) :
    Rd_entry_d i j L ↔ M.mem i α ∧ M.mem j α ∧ (i = j ∨ M.mem i j) :=
  dj_linear_order_read_l k a.relation.order a.linear

theorem dj_diagram_append_l (Z : M.Models ZF) {α L Q G K b Y V d B S P : M.Domain}
    (old : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K)
    (next : Dj_stage_d b Y V) (cut : Ra_cut_d V Y B) (target : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (col : Dj_column_d (kp_pair_l (ZF.modelsKP Z)) α Q G K b Y d S P target.1) :
    ∃ β U Q' G' K' e, M.SuccessorOf β α ∧ Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) β U Q' G' K' ∧
      (∀ i c, Rd_entry_d i c Q' ↔ Rd_entry_d i c Q ∨ i = α ∧ c = d) ∧
      (∀ i a, Rd_entry_d i a K' ↔ Rd_entry_d i a K ∨ i = α ∧ a = b) ∧
      (∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have h := old.relation
  have no := KP.mem_irrefl_d k α
  obtain_dep ⟨β, ob, hβ⟩ := KP.ordinal_successor_l k h.order.ordinal
  obtain_dep ⟨U, ord, lin, _⟩ := it_linear_order_l k ob
  have step i : M.mem i β ↔ M.mem i α ∨ i = α := (hβ i).trans
    (or_congr_right ⟨Z.1.eq_of_same_members i α, fun e => e ▸ fun _ => Iff.rfl⟩)
  have use i j : Rd_entry_d i j U ↔ Rd_entry_d i j L ∨ j = α ∧ (i = α ∨ M.mem i α) := by
    rw [lin, dj_diagram_order_l k old]
    constructor
    · rintro ⟨hi, hj, ij⟩
      rcases (step j).mp hj with hj | rfl
      · exact Or.inl ⟨ij.elim (fun e => e.symm ▸ hj) (fun m => h.order.ordinal.transitive j hj i m), hj, ij⟩
      · exact Or.inr ⟨rfl, ij⟩
    · rintro (⟨hi, hj, ij⟩ | ⟨rfl, eq⟩)
      · exact ⟨(step i).mpr (.inl hi), (step j).mpr (.inl hj), ij⟩
      · exact ⟨(step i).mpr eq.symm, hβ.predecessor_mem, eq⟩
  obtain_dep ⟨Q', qf, qs⟩ := Structure.IsSequenceOfLength.exists_append (value := d) k I
    ⟨h.order.ordinal, h.model_function, h.model_domain⟩ ob hβ
  obtain_dep ⟨K', kf, ks⟩ := Structure.IsSequenceOfLength.exists_append (value := b) k I
    ⟨h.order.ordinal, old.index_function, old.index_domain⟩ ob hβ
  obtain_dep ⟨e, eid, es⟩ := spred_s1_identity_l k target
  obtain_dep ⟨G', gf, gd, gs⟩ := it_finish_maps_kp_l k h.order h.map_function h.map_domain (fun _ hx => hx)
    col.function col.domain (e := e) use ord.relation
  have before i c (hi : M.mem i α) : Rd_entry_d i c Q' ↔ Rd_entry_d i c Q :=
    (qs i c).trans ⟨fun t => t.elim id (fun he => (no (he.1 ▸ hi)).elim), Or.inl⟩
  have tip c : Rd_entry_d α c Q' ↔ c = d := (qs α c).trans
    ⟨fun t => t.elim (fun hq => (no ((h.model_domain α).mpr ⟨c, hq⟩)).elim) And.right, fun eq => Or.inr ⟨rfl, eq⟩⟩
  have olderK i x (hi : M.mem i α) : Rd_entry_d i x K' ↔ Rd_entry_d i x K :=
    (ks i x).trans ⟨fun t => t.elim id (fun he => (no (he.1 ▸ hi)).elim), Or.inl⟩
  have tipK x : Rd_entry_d α x K' ↔ x = b := (ks α x).trans
    ⟨fun t => t.elim (fun hx => (no ((old.index_domain α).mpr ⟨x, hx⟩)).elim) And.right, fun eq => Or.inr ⟨rfl, eq⟩⟩
  have bound {i j f} (hf : It_map_d G i j f) : M.mem i α ∧ M.mem j α := by
    obtain_dep ⟨r, hr, rf⟩ := hf
    exact h.order.bound i j ⟨r, hr, (h.map_domain r).mpr ⟨f, rf⟩⟩
  have gold i j f (hj : M.mem j α) : It_map_d G' i j f ↔ It_map_d G i j f :=
    (gs i j f).trans ⟨fun t => t.elim id (fun he => (no (he.1 ▸ hj)).elim), Or.inl⟩
  have source i c X R (ic : Rd_entry_d i c Q') (s : Smdl_d I c X R) :
      ∃ a U A, Rd_entry_d i a K' ∧ Dj_stage_d a X U ∧ Ra_cut_d U X A ∧ Spred_d I c X A R := by
    rcases (qs i c).mp ic with oldc | ⟨rfl, rfl⟩
    · obtain_dep ⟨a, U, A, ia, hx, cut, st⟩ := old.source i c X R oldc s
      exact ⟨a, U, A, (ks i a).mpr (Or.inl ia), hx, cut, st⟩
    · obtain ⟨rfl, rfl⟩ := smdl_unique_l I s target.1
      exact ⟨b, V, B, (tipK b).mpr rfl, next, cut, target⟩
  have typed i j f c X A R c' Y' B S' (hf : It_map_d G' i j f) (ic : Rd_entry_d i c Q') (jc : Rd_entry_d j c' Q')
      (sx : Spred_d I c X A R) (sy : Spred_d I c' Y' B S') : Spred_s1map_d I c R c' S' f sx.1 sy.1 := by
    rcases (gs i j f).mp hf with hf | ⟨rfl, ⟨rfl, rfl⟩ | fp⟩
    · obtain ⟨hi, hj⟩ := bound hf
      exact old.arrows i j f c X A R c' Y' B S' hf ((before i c hi).mp ic) ((before j c' hj).mp jc) sx sy
    · have ec := (tip c).mp ic
      have ec' := (tip c').mp jc
      subst c c'
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I sx.1 target.1
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I sy.1 target.1
      exact eid
    · have ec' := (tip c').mp jc
      subst c'
      obtain ⟨rfl, rfl⟩ := smdl_unique_l I sy.1 target.1
      exact col.arrows i f c X A R fp ((before i c ((col.domain i).mpr ⟨f, fp⟩)).mp ic) sx
  have ident i f (hf : It_map_d G' i i f) x y (xy : Rd_entry_d x y f) : x = y := by
    rcases (gs i i f).mp hf with hf | ⟨rfl, ⟨_, rfl⟩ | fp⟩
    · exact h.identity i f hf x y xy
    · exact ((es x y).mp xy).2
    · exact (no ((col.domain _).mpr ⟨f, fp⟩)).elim
  have comp i j z f g v (hf : It_map_d G' i j f) (hg : It_map_d G' j z g) (hv : It_map_d G' i z v)
      x y t (xy : Rd_entry_d x y f) (yt : Rd_entry_d y t g) : Rd_entry_d x t v := by
    rcases (gs j z g).mp hg with hg | ⟨rfl, ⟨rfl, rfl⟩ | gp⟩
    · obtain ⟨hj, hz⟩ := bound hg
      exact h.comp i j z f g v ((gold i j f hj).mp hf) hg ((gold i z v hz).mp hv) x y t xy yt
    · have eq := it_finish_unique_kp_l k h.order h.map_function h.map_domain (fun _ h => h) col.function col.domain
        ((gs i _ f).mp hf) ((gs i _ v).mp hv)
      exact eq ▸ ((es y t).mp yt).2 ▸ xy
    · have hf' := (gold i j f ((col.domain j).mpr ⟨g, gp⟩)).mp hf
      rcases (gs i _ v).mp hv with hv | ⟨_, ⟨rfl, _⟩ | vp⟩
      · exact (no (bound hv).2).elim
      · exact (no (bound hf').1).elim
      · exact col.commute i j f v g hf' vp gp x y t xy yt
  have rel : It_rel_diagram_d I β U Q' G' := by
    refine ⟨ord, qf.2.1, qf.2.2, ?_, gf, gd, ?_, ident, comp⟩
    · intro i c ic
      rcases (qs i c).mp ic with ic | ⟨_, rfl⟩
      · exact h.models i c ic
      · exact ⟨Y, S, target.1⟩
    · intro i j f c X R c' Y' S' hf ic jc sx sy
      obtain_dep ⟨_, _, A, _, _, _, px⟩ := source i c X R ic sx
      obtain_dep ⟨_, _, B, _, _, _, py⟩ := source j c' Y' S' jc sy
      have elem := typed i j f c X A R c' Y' B S' hf ic jc px py
      exact ⟨elem.inject, fun x y u v => spred_s1_atoms_l I k px py elem (x := x) (y := y) (u := u) (v := v)⟩
  have critical i j f x y (hf : It_map_d G' i j f) (ix : Rd_entry_d i x K') (jy : Rd_entry_d j y K') :
      Rd_entry_d x y f := by
    rcases (gs i j f).mp hf with hf | ⟨rfl, ⟨rfl, rfl⟩ | fp⟩
    · obtain ⟨hi, hj⟩ := bound hf
      exact old.critical i j f x y hf ((olderK i x hi).mp ix) ((olderK j y hj).mp jy)
    · have ex := (tipK x).mp ix
      have ey := (tipK y).mp jy
      exact (es x y).mpr ⟨ex.symm ▸ next.index, ex.trans ey.symm⟩
    · have ey := (tipK y).mp jy
      exact ey.symm ▸ col.critical i x f ((olderK i x ((col.domain i).mpr ⟨f, fp⟩)).mp ix) fp
  have linear i j (hi : M.mem i β) (hj : M.mem j β) : Rd_entry_d i j U ∨ Rd_entry_d j i U := by
    rcases KP.ordinal_trichotomy_l k (ob.mem hi) (ob.mem hj) with rfl | ij | ji
    · exact Or.inl (ord.refl i hi)
    · exact Or.inl ((lin i j).mpr ⟨hi, hj, Or.inr ij⟩)
    · exact Or.inr ((lin j i).mpr ⟨hj, hi, Or.inr ji⟩)
  exact ⟨β, U, Q', G', K', e, hβ, ⟨rel, linear, kf.2.1, kf.2.2, source, typed, critical⟩, qs, ks, gs, es⟩

theorem dj_limit_column_l (Z : M.Models ZF) {α L Q G K b Y V P : M.Domain}
    (old : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K) (ne : ∃ i, M.mem i α)
    (succ : Dj_limit_succ_d α L Q G K b Y V P) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ d W, ∃ target : Spred_d I d Y V W, Dj_stage_d b Y V ∧ Dj_column_d I α Q G K b Y d W P target.1 := by
  let k := ZF.modelsKP Z
  have s := succ
  obtain_dep ⟨A, p, H, R, q, c, C, S, E, F, raw, iso, _, _, _, _⟩ := s
  obtain_dep ⟨A', p', H', R', q', c', C', S', E', raw', lift⟩ := dj_jensen_limit_l Z old ne
  obtain ⟨_, _, _, _, eC, _, eE⟩ := raw.unique_l k raw'
  have wf := eE ▸ eC ▸ iso.well_founded_l k
  obtain_dep ⟨Y', F', V', d, W, P', b', iso', mark, target, cone, proj, stage, elem, crit⟩ := lift wf
  have seed : ∃ i, M.mem i α ∧ ∃ a, Rd_entry_d i a K := ne.imp fun i hi => ⟨hi, (old.index_domain i).mp hi⟩
  have s' : Dj_limit_succ_d α L Q G K b' Y' V' P' :=
    ⟨A', p', H', R', q', c', C', S', E', F', raw', iso', mark, proj, seed, crit⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := s'.unique_l Z succ
  exact ⟨d, W, target, stage, cone.function, cone.domain,
    fun i f c X A R fi ic s => elem ⟨i, c, X, A, R, f, ic, fi, s⟩,
    cone.commute, crit⟩

end YesMetaZFC.SetTheory.InnerModel
