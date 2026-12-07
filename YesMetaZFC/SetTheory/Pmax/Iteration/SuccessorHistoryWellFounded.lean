import YesMetaZFC.SetTheory.Pmax.Iteration.PrecipitousImage
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationPair
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorWellFounded
import YesMetaZFC.SetTheory.Pmax.Hull.WeakGround

section _merged_0_PrecipitousCut
/-! # 共同幂集与代表闭性推出截面的 precipitousness 转移 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 在 KP 内把原图与差集上的常值图并起来，随后由子集闭性取回原图。 -/
private theorem il_pad_function_l (kp : M.Models KP) {w k D F : M.Domain}
    (sub : M.MemberSubset w k) (wd : M.mem w D) (fn : Fn0_d w D F) :
    ∃ G, Fn0_d k D G ∧ M.MemberSubset F G := by
  obtain_dep ⟨A,da⟩ := KP.difference_exists_d kp w k
  obtain_dep ⟨W,sw⟩ := KP.exists_singleton kp w
  obtain_dep ⟨C,prod⟩ := KP.kprod_exists_l kp A W
  obtain_dep ⟨G,uni⟩ := KP.exists_unionOfTwo kp F C
  have inc : M.MemberSubset F G := fun p h => (uni p).mpr (.inl h)
  have law x y : Rd_entry_d x y G ↔ Rd_entry_d x y F ∨ M.mem x k ∧ ¬ M.mem x w ∧ y = w := by
    constructor
    · rintro ⟨p,xy,hp⟩
      rcases (uni p).mp hp with h | h
      · exact .inl ⟨p,xy,h⟩
      · obtain_dep ⟨a,ha,b,hb,ab⟩ := (prod p).mp h
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ab
        exact .inr ⟨((da x).mp ha).1,((da x).mp ha).2,(sw y).mp hb⟩
    · rintro (⟨p,xy,hp⟩ | ⟨xk,xw,eq⟩)
      · exact ⟨p,xy,inc p hp⟩
      · subst y
        obtain_dep ⟨p,xw'⟩ := (kp_pair_l kp).total x w
        exact ⟨p,xw',(uni p).mpr (.inr ((prod p).mpr ⟨x,(da x).mpr ⟨xk,xw⟩,w,(sw w).mpr rfl,xw'⟩))⟩
  refine ⟨G,⟨?_,?_,?_⟩,inc⟩
  · intro p hp
    rcases (uni p).mp hp with h | h
    · obtain_dep ⟨x,xw,y,yd,xy⟩ := fn.1 p h
      exact ⟨x,sub x xw,y,yd,xy⟩
    · obtain_dep ⟨x,xa,y,yw,xy⟩ := (prod p).mp h
      exact ⟨x,((da x).mp xa).1,y,((sw y).mp yw).symm ▸ wd,xy⟩
  · intro x xk
    by_cases xw : M.mem x w
    · obtain_dep ⟨y,yd,xy⟩ := fn.2.1 x xw
      exact ⟨y,yd,(law x y).mpr (.inl xy)⟩
    · exact ⟨w,wd,(law x w).mpr (.inr ⟨xk,xw,rfl⟩)⟩
  · intro x _ a ad b bd xa xb
    rcases (law x a).mp xa with xa | ⟨_,xw,ea⟩
    · have xw := (fn.bound_l xa).1
      exact ((law x b).mp xb).elim (fun h => fn.2.2 x xw a ad b bd xa h) (fun h => (h.2.1 xw).elim)
    · exact ((law x b).mp xb).elim (fun h => (xw (fn.bound_l h).1).elim) (fun h => ea.trans h.2.2.symm)

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一实际成员截面的内部 precipitousness 等价。只消费 KP、已有预算和 ω 包含于 κ。 -/
theorem il_cut_precipitous_l {c N R d D S m ω κ J P : M.Domain}
    (s : Ssub_d I c d N R D S) (mN : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (wD : M.mem ω D) (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) s.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) s.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) s.source.2.1)
      ⟨κ,s.subset κ kD⟩ ⟨m,mN⟩ ⟨P,pN⟩) :
    let L := smdl_structure_l I (R := S) s.target.2.1
    let K := smdl_structure_l I (R := R) s.source.2.1
    let e := il_cut_map_l Z s
    let w : L.Domain := ⟨ω,wD⟩
    let k : L.Domain := ⟨κ,kD⟩
    let j : L.Domain := ⟨J,jD⟩
    L.IsOmega w → L.MemberSubset w k →
      (Id_precipitous_d w k j ↔ Id_precipitous_d (M := K) (e w) (e k) (e j)) := by
  dsimp only
  let L := smdl_structure_l I (R := S) s.target.2.1
  let K := smdl_structure_l I (R := R) s.source.2.1
  let e := il_cut_map_l Z s
  let w : L.Domain := ⟨ω,wD⟩
  let k : L.Domain := ⟨κ,kD⟩
  let j : L.Domain := ⟨J,jD⟩
  let m₀ : K.Domain := ⟨m,mN⟩
  let p : L.Domain := ⟨P,(cut P).mpr budget.2.2.1⟩
  intro hw wk
  have ei := il_cut_map_inj_l Z s
  have full := il_cut_map_full_l Z s mN cut budget.1
  have range (x : K.Domain) : K.mem x m₀ ↔ ∃ a : L.Domain, e a = x :=
    ⟨fun h => ⟨⟨x.val,(cut x.val).mpr h⟩,Subtype.ext rfl⟩,
      fun ⟨a,eq⟩ => eq ▸ (cut a.val).mp a.property⟩
  apply il_precipitous_image_l kpD.1 (KP.exists_pair kpD) kpN.1 e ei full hw
    (k := k) (j := j) (p := p) (d := m₀) budget.2.2.2.1
    (budget.1 _ budget.2.2.1) (budget.2.2.2.2.1 (e p) budget.2.2.1)
  intro F fn
  have wP : K.mem (e w) m₀ := (cut ω).mp wD
  obtain_dep ⟨G,fg,sub⟩ := il_pad_function_l kpN ((image_subset_iff_l e ei full).mpr wk) wP fn
  have gM := budget.2.2.2.2.2 G fg
  exact (range F).mp (budget.2.2.2.2.1 G gM F sub)

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PrecipitousCut

section _merged_1_PrecipitousHistory
/-! # 实际全长迭代各行的内部 precipitousness -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原关系初等箭头搬运源内的分割判据。 -/
theorem il_native_precipitous_image_l {ω N d R C b T q κ J w k j : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I d N R) (dst : Smdl_d I b C T)
    (map : Smap_d I ω d b N C q) (kpN : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (ww : Rd_entry_d ω w q) (kk : Rd_entry_d κ k q) (jj : Rd_entry_d J j q)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1)
      ⟨ω,map.1.1.input_mem_of_pairMember ww⟩ ⟨κ,map.1.1.input_mem_of_pairMember kk⟩
      ⟨J,map.1.1.input_mem_of_pairMember jj⟩) :
    Id_precipitous_d (M := smdl_structure_l I (R := T) dst.2.1)
      ⟨w,map.1.1.output_mem_of_pairMember ww⟩ ⟨k,map.1.1.output_mem_of_pairMember kk⟩
      ⟨j,map.1.1.output_mem_of_pairMember jj⟩ := by
  have kpC := map.native_models_l Z hw src dst kpN
  let A := smdl_structure_l I (R := R) src.2.1
  let B := smdl_structure_l I (R := T) dst.2.1
  let ρ : Env A 3 := ⟨fun n => [⟨ω,map.1.1.input_mem_of_pairMember ww⟩,⟨κ,map.1.1.input_mem_of_pairMember kk⟩,⟨J,map.1.1.input_mem_of_pairMember jj⟩].get n,
    fun _ => ⟨ω,map.1.1.input_mem_of_pairMember ww⟩⟩
  let η : Env B 3 := ⟨fun n => [⟨w,map.1.1.output_mem_of_pairMember ww⟩,⟨k,map.1.1.output_mem_of_pairMember kk⟩,
    ⟨j,map.1.1.output_mem_of_pairMember jj⟩].get n,fun _ => ⟨w,map.1.1.output_mem_of_pairMember ww⟩⟩
  let f := id_precipitous_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have tr := smap_source_l I Z hw src dst map f (id_precipitous_m_freeClosed _ _ _ rfl rfl rfl) ρ η
    (Fin.cases ww (Fin.cases kk (Fin.cases jj (fun i => Fin.elim0 i))))
  exact (id_precipitous_sat_l kpC.1 η ..).mp (tr.mp ((id_precipitous_sat_l kpN.1 ρ ..).mpr prec))

/-- 根小模型的分割判据经成员截面转移到大根，再沿实际根箭头传到任意大行。 -/
theorem il_lifted_precipitous_l {ω z κ J V c m D d N R S P i q b C T w k j : M.Domain}
    {v : Fin 8 → M.Domain} (hw : M.IsOmega ω) (h : Il_lifted_d Z ω z κ J V c m D v)
    (sub : Ssub_d I c d N R D S) (mN : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R)
    (wD : M.mem ω D) (kD : M.mem κ D) (jD : M.mem J D) (pN : M.mem P N)
    (kpD : (smdl_structure_l I (R := S) sub.target.2.1).Models KP)
    (kpN : (smdl_structure_l I (R := R) sub.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) sub.source.2.1)
      ⟨κ,sub.subset κ kD⟩ ⟨m,mN⟩ ⟨P,pN⟩)
    (wm : (smdl_structure_l I (R := S) sub.target.2.1).IsOmega ⟨ω,wD⟩)
    (wk : (smdl_structure_l I (R := S) sub.target.2.1).MemberSubset ⟨ω,wD⟩ ⟨κ,kD⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := S) sub.target.2.1) ⟨ω,wD⟩ ⟨κ,kD⟩ ⟨J,jD⟩)
    (bi : Rd_entry_d i b (v 4)) (dst : Smdl_d I b C T)
    (zi : It_map_d (v 5) z i q) (ww : Rd_entry_d ω w q) (kk : Rd_entry_d κ k q) (jj : Rd_entry_d J j q) :
    let map := h.1.elementary z i q c N R b C T zi h.2.2.1.1 bi sub.source dst
    Id_precipitous_d (M := smdl_structure_l I (R := T) dst.2.1)
      ⟨w,map.1.1.output_mem_of_pairMember ww⟩ ⟨k,map.1.1.output_mem_of_pairMember kk⟩
      ⟨j,map.1.1.output_mem_of_pairMember jj⟩ := by
  dsimp only
  have root := (il_cut_precipitous_l Z sub mN cut wD kD jD pN kpD kpN budget wm wk).mp prec
  have map := h.1.elementary z i q c N R b C T zi h.2.2.1.1 bi sub.source dst
  exact il_native_precipitous_image_l Z hw sub.source dst map kpN ww kk jj root

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PrecipitousHistory

section _merged_2_SuccessorHistoryWellFounded
/-! # 从实际全长提升史排除首次后继失败 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨w,wx,ww⟩ := mq.1.1.2.2 ω wN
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
      obtain_dep ⟨A,β,F,r⟩ := rankX x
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
  obtain_dep ⟨H,n,X,S,q,ζ,J',f,L,b',C',T',l,_,kn,pre,zq,kζ,jJ,_,_,ib',_,archive⟩ := h.2.2.2.1 i k hi ik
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
      · obtain_dep ⟨k,ki,bk⟩ := earlier
        obtain_dep ⟨j,le,bj,min⟩ := ih k ki bk
        obtain_dep ⟨a,_,_,_,ia,_⟩ := bi
        have ii := (h.1.model_domain i).mpr ⟨a,ia⟩
        have ji := le.elim (fun eq => eq.symm ▸ ki) (fun jk => (h.1.order.ordinal.mem ii).transitive k ki j jk)
        exact ⟨j,Or.inr ji,bj,min⟩
      · exact ⟨i,Or.inl rfl,bi,fun k ki bk => earlier ⟨k,ki,bk⟩⟩
  obtain_dep ⟨j,le,⟨a,B,S,ms,ja,bj⟩,min⟩ := find i ⟨b,C,T,dst,ib,bad⟩
  have good k (kj : M.mem k j) n X U (kn : Rd_entry_d k n (v 4)) (pre : Smdl_d I n X U) :=
    Classical.byContradiction (fun hn => min k kj ⟨n,X,U,pre,kn,hn⟩)
  have lim := il_lifted_first_bad_limit_l Z hw h src kp weak th rank wω ideal prec hz root ja ms good bj
  exact_pack ⟨j,a,B,S,ms,le,ja,lim,bj,good⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_SuccessorHistoryWellFounded
