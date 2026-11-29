import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorWellFounded
import YesMetaZFC.SetTheory.Pmax.Iteration.PrecipitousHistory
import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround

/-! # 从实际全长提升史排除首次后继失败 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem il_row_wf_l {c N R b C T : M.Domain}
    (src : Smdl_d I c N R) (dst : Smdl_d I b C T) (eq : b = c)
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.2.1).mem) :
    _root_.WellFounded (smdl_structure_l I (R := T) dst.2.1).mem := by
  subst b
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst src
  exact wf

private theorem il_archived_successor_wf_l {ω c N R κ J n X S q ζ J' L b C T l : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c N R)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (th : Sc_theory_d I ω N R)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1))
    {wN : M.mem ω N} {kN : M.mem κ N} {jN : M.mem J N}
    (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega ⟨ω,wN⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,kN⟩ ⟨J,jN⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩)
    (pre : Smdl_d I n X S) (mq : Smap_d I ω c n N X q)
    (kζ : Rd_entry_d κ ζ q) (jJ : Rd_entry_d J J' q)
    (archive : Il_succ_d I ω n X S ζ J' L b C T l)
    (dst : Smdl_d I b C T) (wf : _root_.WellFounded (smdl_structure_l I (R := S) pre.2.1).mem) :
    _root_.WellFounded (smdl_structure_l I (R := T) dst.2.1).mem := by
  have kX := mq.native_models_l Z hw src pre kp
  have ground := mh_weak_ground_image_l Z hw src pre mq kp weak
  have thX := th.map_l I Z hw src pre mq
  have rankX := (il_local_rank_iff_l Z hw src pre mq kp).mp rank
  obtain ⟨w,wx,ww⟩ := mq.1.1.2.2 ω wN
  let K := smdl_structure_l I (R := S) pre.2.1
  let ρ : Env (smdl_structure_l I (R := R) src.2.1) 1 := ⟨fun _ => ⟨ω,wN⟩,fun _ => ⟨ω,wN⟩⟩
  let σ : Env K 1 := ⟨fun _ => ⟨w,wx⟩,fun _ => ⟨w,wx⟩⟩
  let φ := Formula.isOmega (.newest : Term 1)
  have wm : K.IsOmega ⟨w,wx⟩ := (Formula.satisfies_isOmega_iff σ .newest).mp
    ((smap_source_l I Z hw src pre mq φ (Formula.isOmega_freeClosed _ rfl) ρ σ (fun _ => ww)).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr wω))
  have idX := il_native_ideal_image_l Z hw src pre mq kζ jJ ideal
  have prX := il_native_precipitous_image_l Z hw src pre mq kp ww kζ jJ prec
  exact il_succ_external_wf_l Z pre dst archive hw (mq.1.1.output_mem_of_pairMember kζ)
    (mq.1.1.output_mem_of_pairMember jJ) kX thX ground.sep ground.power wf wm idX prX ground.enum (fun x => by
      obtain ⟨A,β,F,r⟩ := rankX x
      exact ⟨A,r.1,r.2.1⟩)

/-- 从原史提取实际后继商及前驱的根箭头，再在该前驱内取得所有所需公理和局部秩。 -/
theorem il_lifted_successor_wf_l {ω z κ J V c m D N R : M.Domain} {v : Fin 8 → M.Domain}
    (hw : M.IsOmega ω) (h : Il_lifted_d Z ω z κ J V c m D v)
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (th : Sc_theory_d I ω N R)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1))
    {wN : M.mem ω N} {kN : M.mem κ N} {jN : M.mem J N}
    (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega ⟨ω,wN⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,kN⟩ ⟨J,jN⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩)
    {i k b C T : M.Domain}
    (ik : M.SuccessorOf i k)
    (before : ∀ n X S, Rd_entry_d k n (v 4) → ∀ pre : Smdl_d I n X S,
      _root_.WellFounded (smdl_structure_l I (R := S) pre.2.1).mem)
    (ib : Rd_entry_d i b (v 4)) (dst : Smdl_d I b C T) :
    _root_.WellFounded (smdl_structure_l I (R := T) dst.2.1).mem := by
  have hi := (h.1.model_domain i).mpr ⟨b,ib⟩
  obtain ⟨H,n,X,S,q,ζ,J',f,L,b',C',T',l,_,kn,pre,zq,kζ,jJ,_,_,ib',_,archive⟩ := h.2.2.2.1 i k hi ik
  have wf := before n X S kn pre
  have mq := h.1.elementary z k q c N R n X S zq h.2.2.1.1 kn src pre
  have target := (archive.arrow_l Z).1
  have good := il_archived_successor_wf_l Z hw src kp weak th rank wω ideal prec pre mq kζ jJ archive target wf
  have eb := h.1.model_function.2 i b' b ib' ib
  exact il_row_wf_l Z target dst eb.symm good

/-- 一旦某大行是首个外部不良基行，它在原序数史中只能位于极限。 -/
theorem il_lifted_first_bad_limit_l {ω z κ J V c m D N R : M.Domain} {v : Fin 8 → M.Domain}
    (hw : M.IsOmega ω) (h : Il_lifted_d Z ω z κ J V c m D v)
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (th : Sc_theory_d I ω N R)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1))
    {wN : M.mem ω N} {kN : M.mem κ N} {jN : M.mem J N}
    (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega ⟨ω,wN⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,kN⟩ ⟨J,jN⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩)
    {i b C T : M.Domain} (hz : ∀ x, ¬ M.mem x z)
    (root : _root_.WellFounded (smdl_structure_l I (R := R) src.2.1).mem)
    (ib : Rd_entry_d i b (v 4)) (dst : Smdl_d I b C T)
    (earlier : ∀ k, M.mem k i → ∀ n X S, Rd_entry_d k n (v 4) → ∀ pre : Smdl_d I n X S,
      _root_.WellFounded (smdl_structure_l I (R := S) pre.2.1).mem)
    (bad : ¬ _root_.WellFounded (smdl_structure_l I (R := T) dst.2.1).mem) : M.IsLimitOrdinal i := by
  have hi := (h.1.model_domain i).mpr ⟨b,ib⟩
  rcases (h.1.order.ordinal.mem hi).classify Z.1 with empty | ⟨k,_,ks⟩ | lim
  · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (empty x) (hz x))
    have eb := h.1.model_function.2 z b c (eq ▸ ib) h.2.2.1.1
    exact (bad (il_row_wf_l Z src dst eb root)).elim
  · have ki := ks.predecessor_mem
    exact (bad (il_lifted_successor_wf_l Z hw h src kp weak th rank wω ideal prec ks (earlier k ki) ib dst)).elim
  · exact lim

/-- 从任一实际坏行选出最早的外部坏行。所选行位于该行或更早处，且必为极限。 -/
theorem il_lifted_select_bad_limit_l {ω z κ J V c m D N R : M.Domain} {v : Fin 8 → M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (h : Il_lifted_d Z ω z κ J V c m D v)
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (weak : Mh_weak_ground_d kp) (th : Sc_theory_d I ω N R)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1))
    {wN : M.mem ω N} {kN : M.mem κ N} {jN : M.mem J N}
    (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega ⟨ω,wN⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,kN⟩ ⟨J,jN⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩)
    (hz : ∀ x, ¬ M.mem x z) (root : WellFounded (smdl_structure_l I (R := R) src.2.1).mem)
    {i b C T : M.Domain} (ib : Rd_entry_d i b (v 4)) (dst : Smdl_d I b C T)
    (bad : ¬ WellFounded (smdl_structure_l I (R := T) dst.2.1).mem) :
    ∃ j a B S, ∃ ms : Smdl_d I a B S,
      (j = i ∨ M.mem j i) ∧ Rd_entry_d j a (v 4) ∧ M.IsLimitOrdinal j ∧
      ¬ WellFounded (smdl_structure_l I (R := S) ms.2.1).mem ∧
      ∀ k, M.mem k j → ∀ n X U, Rd_entry_d k n (v 4) → ∀ pre : Smdl_d I n X U,
        WellFounded (smdl_structure_l I (R := U) pre.2.1).mem := by
  classical
  let Bad (j : M.Domain) : Prop := ∃ a B S, ∃ ms : Smdl_d I a B S,
    Rd_entry_d j a (v 4) ∧ ¬ WellFounded (smdl_structure_l I (R := S) ms.2.1).mem
  have find (i : M.Domain) : Bad i →
      ∃ j, (j = i ∨ M.mem j i) ∧ Bad j ∧ ∀ k, M.mem k j → ¬ Bad k := by
    induction i using wf.induction with
    | h i ih =>
      intro bi
      by_cases earlier : ∃ k, M.mem k i ∧ Bad k
      · obtain ⟨k,ki,bk⟩ := earlier
        obtain ⟨j,le,bj,min⟩ := ih k ki bk
        obtain ⟨a,_,_,_,ia,_⟩ := bi
        have ii := (h.1.model_domain i).mpr ⟨a,ia⟩
        have ji := le.elim (fun eq => eq.symm ▸ ki) (fun jk => (h.1.order.ordinal.mem ii).transitive k ki j jk)
        exact ⟨j,Or.inr ji,bj,min⟩
      · exact ⟨i,Or.inl rfl,bi,fun k ki bk => earlier ⟨k,ki,bk⟩⟩
  obtain ⟨j,le,⟨a,B,S,ms,ja,bj⟩,min⟩ := find i ⟨b,C,T,dst,ib,bad⟩
  have good k (kj : M.mem k j) n X U (kn : Rd_entry_d k n (v 4)) (pre : Smdl_d I n X U) :=
    Classical.byContradiction (fun hn => min k kj ⟨n,X,U,pre,kn,hn⟩)
  have lim := il_lifted_first_bad_limit_l Z hw h src kp weak th rank wω ideal prec hz root ja ms good bj
  exact ⟨j,a,B,S,ms,le,ja,lim,bj,good⟩

end YesMetaZFC.SetTheory.Pmax
