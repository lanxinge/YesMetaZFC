import YesMetaZFC.Model.SetTheory.Multiverse.ObserverForcingSyntax
import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Multiverse.StandardSystem
import YesMetaZFC.Model.SetTheory.DependentChoice
import YesMetaZFC.Model.SetTheory.ProjectEmbedding

/-! # 集合码的标准系统

对背景的内部 ω 递归，给出读入被编码模型的数码图。标准数码沿图送往
同一个标准数码。用这张集合图拉回迹，再把有限迹沿背景的非标准截面溢出。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Surface
universe u v
variable {H : Structure.{u}} (I : kpair_convention_l.Interpretation H)

/-- 隶属同构保留每个标准数码及其成员关系。 -/
theorem gh_mem_ssy_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (o : Function.Surjective e) (m : ∀ x y, M.mem x y ↔ N.mem (e x) (e y)) (P : Nat → Prop) :
    Mv_ssy_d M P ↔ Mv_ssy_d N P := by
  have num (n : Nat) (x : M.Domain) : Num_d n x ↔ Num_d n (e x) := by
    let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    exact (num_sat_l n ρ .newest).symm.trans ((formula_image_l e o m (num_m n .newest) ρ).trans
      (num_sat_l n (image_env_l e ρ) .newest))
  have trace (a : M.Domain) (n : Nat) : Mv_trace_d a n ↔ Mv_trace_d (e a) n := by
    refine ⟨fun ⟨x,nx,h⟩ => ⟨e x,(num n x).mp nx,(m x a).mp h⟩,?_⟩
    rintro ⟨x,nx,h⟩
    obtain ⟨y,rfl⟩ := o x
    exact ⟨y,(num n y).mpr nx,(m y a).mpr h⟩
  refine ⟨fun ⟨a,h⟩ => ⟨e a,fun n => (trace a n).symm.trans (h n)⟩,?_⟩
  rintro ⟨b,h⟩
  obtain ⟨a,rfl⟩ := o b
  exact ⟨a,fun n => (trace a n).trans (h n)⟩

set_predicate Mv_succ_at_d / mv_succ_at_m (X R a b) in H using I :=
  ⟪rr_rel_anchor_sat_l[⟨Formula.isSuccessor .newest (.bound 1),
    Formula.isSuccessor_freeClosed _ _ rfl rfl⟩] (X,R,rowₛ[b,a])⟫

theorem mv_succ_at_read_l (K : Mv_code_m I) (a b : K.native_l.Domain) :
    Mv_succ_at_d I K.carrier K.rel a.val b.val ↔ K.native_l.SuccessorOf b a := by
  let ρ : Env K.native_l 2 := ⟨sp_cons b (sp_cons a Fin.elim0),fun _ => a⟩
  refine Iff.trans ?_ (Formula.satisfies_isSuccessor_iff ρ .newest (.bound 1))
  change Rr_denote_d I K.carrier K.rel (Formula.isSuccessor .newest (.bound 1))
    (sp_cons b.val (sp_cons a.val Fin.elim0)) ↔ _
  have h : (fun i => (ρ.bound i).val) = sp_cons b.val (sp_cons a.val Fin.elim0) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  rw [← h]
  exact mv_rel_read_l I K _ (Formula.isSuccessor_freeClosed _ _ rfl rfl) ρ

theorem gh_num_graph_l (B : Mv_bg_m.{u}) (K : B.world_m) (Z : K.native_l.Models KP) :
    ∃ g, B.model.IsSetFunctionFromTo B.pair_l g B.omega K.carrier ∧
      ∀ n i (x : K.native_l.Domain), Num_d n i → B.model.PairMember B.pair_l i x.val g → Num_d n x := by
  let ρ : Env B.model 2 := ⟨sp_cons K.rel (sp_cons K.carrier Fin.elim0),fun _ => K.carrier⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 3)) (mv_succ_at_m (.bound 3) (.bound 2) (.bound 1) .newest) }
  have read (a : K.native_l.Domain) (b : B.model.Domain) : φ.denote ρ a.val b ↔
      ∃ hb : B.model.mem b K.carrier, K.native_l.SuccessorOf ⟨b,hb⟩ a := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,mv_succ_at_sat_l B.pair_l]
    exact ⟨fun ⟨hb,s⟩ => ⟨hb,(mv_succ_at_read_l B.pair_l K a ⟨b,hb⟩).mp s⟩,
      fun ⟨hb,s⟩ => ⟨hb,(mv_succ_at_read_l B.pair_l K a ⟨b,hb⟩).mpr s⟩⟩
  obtain_dep ⟨g,hg,edge⟩ := ZF.exists_setFunctionFromTo_of_denote B.zf B.pair_l
    (source := K.carrier) (target := K.carrier) φ ρ (fun a ha => by
      obtain_dep ⟨b,hb⟩ := KP.exists_insert Z (⟨a,ha⟩ : K.native_l.Domain) ⟨a,ha⟩
      have s : K.native_l.SuccessorOf b ⟨a,ha⟩ := fun _ => (hb _).trans
        (or_congr Iff.rfl ⟨fun e => e ▸ fun _ => Iff.rfl,fun e => Z.1.eq_of_same_members _ _ e⟩)
      exact ⟨b.val,(read ⟨a,ha⟩ b.val).mpr ⟨b.property,s⟩⟩) (by
        intro a ha b c hb hc
        obtain_dep ⟨hb,s⟩ := (read ⟨a,ha⟩ b).mp hb
        obtain_dep ⟨hc,t⟩ := (read ⟨a,ha⟩ c).mp hc
        exact congrArg Subtype.val (Z.1.eq_of_same_members ⟨b,hb⟩ ⟨c,hc⟩ (fun x => (s x).trans (t x).symm)))
    (fun a b ha h => ((read ⟨a,ha⟩ b).mp h).1)
  obtain_dep ⟨o,ho⟩ := num_exists_l Z 0
  obtain_dep ⟨f,hf,z,s⟩ := ZFC.iterate_l B.pair_l B.zf B.natural hg o.property
  refine ⟨f,hf,?_⟩
  intro n
  induction n with
  | zero =>
    intro i x hi hx
    exact Subtype.ext (hf.1.2 i o.val x.val (z i hi) hx) ▸ ho
  | succ n ih =>
    rintro j y ⟨i,ni,ji⟩ jy
    obtain_dep ⟨x,hx,ix⟩ := hf.2.2 i (num_mem_l B.zf.1 B.natural ni)
    let t : K.native_l.Domain := ⟨x,hx⟩
    exact ⟨t,ih i t ni ix,((read t y.val).mp ((edge x y.val).mp (s i j x y.val ji ix jy)).2).2⟩

set_predicate Mv_trace_pull_d / mv_trace_pull_m (X R g a i) in H using I :=
  ⟪∃ x ∈ X, Formula.satisfies_orderedPairMem_iff(i,x,g) ∧
    Formula.satisfies_orderedPairMem_iff(x,a,R)⟫

set_predicate Mv_trace_prefix_d / mv_trace_prefix_m (X R g a n) in H using I :=
  ⟪∃ x ∈ X, ∀ i ∈ n, i ∈ a ↔ Mv_trace_pull_d(X,R,g,x,i)⟫

theorem gh_coded_ssy_l (B : Mv_bg_m.{u}) (ns : ¬ Omega_std_d B.omega)
    (K : B.world_m) (Z : K.native_l.Models KP) (P : Nat → Prop) :
    Mv_ssy_d K.native_l P ↔ Mv_ssy_d B.model P := by
  classical
  let I := B.pair_l
  let W := ZF.modelsKP B.zf
  obtain_dep ⟨g,hg,numeral⟩ := gh_num_graph_l B K Z
  obtain_dep ⟨v,hv⟩ := Classical.axiomOfChoice (num_exists_l W)
  have trace (a : K.native_l.Domain) {n i} (hi : Num_d n i) :
      Mv_trace_pull_d I K.carrier K.rel g a.val i ↔ Mv_trace_d a n := by
    obtain_dep ⟨x,hx,ix⟩ := hg.2.2 i (num_mem_l W.1 B.natural hi)
    let t : K.native_l.Domain := ⟨x,hx⟩
    have nt := numeral n i t hi ix
    constructor
    · rintro ⟨y,_,iy,ya⟩
      refine ⟨t,nt,?_⟩
      change B.model.PairMember I x a.val K.rel
      rw [hg.1.2 i x y ix iy]
      exact ya
    · rintro ⟨y,ny,ya⟩
      have e : y = t := num_unique_l Z.1 ny nt
      change B.model.PairMember I y.val a.val K.rel at ya
      rw [e] at ya
      exact ⟨x,hx,ix,ya⟩
  constructor
  · rintro ⟨a,ha⟩
    let ρ : Env B.model 4 := ⟨sp_cons a.val (sp_cons g (sp_cons K.rel (sp_cons K.carrier Fin.elim0))),fun _ => g⟩
    let φ : UnarySchema 4 := { code := closedₛ mv_trace_pull_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨b,hb⟩ := ZF.separation_exists_d B.zf φ ρ B.omega
    refine ⟨b,fun n => ?_⟩
    have rd := mv_trace_pull_sat_l I (ρ.push (v n)) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    exact ⟨fun ⟨i,ni,ib⟩ => (ha n).mp ((trace a ni).mp
      ((mv_trace_pull_sat_l I (ρ.push i) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp ((hb i).mp ib).2)),
      fun hn => ⟨v n,hv n,(hb _).mpr ⟨num_mem_l W.1 B.natural (hv n),rd.mpr ((trace a (hv n)).mpr ((ha n).mpr hn))⟩⟩⟩
  · rintro ⟨a,ha⟩
    let ρ : Env B.model 4 := ⟨sp_cons a (sp_cons g (sp_cons K.rel (sp_cons K.carrier Fin.elim0))),fun _ => g⟩
    let φ : UnarySchema 4 := { code := closedₛ mv_trace_prefix_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have spec i : φ.denote ρ i ↔ Mv_trace_prefix_d I K.carrier K.rel g a i :=
      mv_trace_prefix_sat_l I (ρ.push i) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    let U := Mv_trace_prefix_d I K.carrier K.rel g a
    have sep : ∃ s, ∀ i, B.model.mem i s ↔ B.model.mem i B.omega ∧ U i := by
      obtain_dep ⟨s,hs⟩ := ZF.separation_exists_d B.zf φ ρ B.omega
      exact ⟨s,fun i => (hs i).trans (and_congr_right fun _ => spec i)⟩
    have bit (n : Nat) {i} (ni : Num_d n i) : B.model.mem i a ↔ P n := by
      exact ⟨fun h => (ha n).mp ⟨i,ni,h⟩,fun p => by
        obtain_dep ⟨j,nj,hj⟩ := (ha n).mpr p
        exact num_unique_l W.1 nj ni ▸ hj⟩
    have finite n : U (v n) := by
      obtain_dep ⟨x,hx⟩ := gh_trace_finite_l Z ((List.range n).filter (fun k => decide (P k)))
      refine ⟨x.val,x.property,fun i hi => ?_⟩
      obtain_dep ⟨k,nk⟩ := (num_members_l W.1 (hv n)).mp hi
      exact (bit k.val nk).trans (((trace x nk).trans
        ((hx k.val).trans (by simp [k.isLt]))).symm)
    obtain_dep ⟨d,nd⟩ := omega_nonstd_l ns
    obtain_dep ⟨n,nn,_,x,hx,e⟩ := ((std_spill_of_sep_l W B.natural ns sep).mp (by
      rintro i ⟨n,ni⟩
      refine ⟨⟨v (n+1),num_mem_l W.1 B.natural (hv (n+1))⟩,⟨n+1,hv (n+1)⟩,
        num_lt_l W.1 ni (hv (n+1)) (Nat.lt_succ_self _),finite (n+1)⟩)) d nd
    let t : K.native_l.Domain := ⟨x,hx⟩
    exact ⟨t,fun k => (trace t (hv k)).symm.trans
      ((e (v k) (ns_above_l W B.natural n.property nn ⟨k,hv k⟩)).symm.trans (bit k (hv k)))⟩

end YesMetaZFC.SetTheory.Multiverse
