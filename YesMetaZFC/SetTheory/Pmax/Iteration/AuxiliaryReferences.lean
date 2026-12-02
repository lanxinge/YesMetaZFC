import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryCollapse
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.Model.Forcing.Extension.WeakOperations
import YesMetaZFC.Model.Forcing.External.ZFCBase
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 一次弱坍缩产生固定秩域和固定参数的共同数字副本 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u v
variable {M : Structure.{u}}

/-- 在成员满像下，零与后继保持。地面外部基础保证检查 ω 仍被每个目标归纳集包含。 -/
theorem il_aux_omega_image_l {E : Structure.{v}} (kp : M.Models KP)
    (wf : _root_.WellFounded M.mem) (ext : Extensional E) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (full : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω : M.Domain} (hw : M.IsOmega ω) : E.IsOmega (e ω) := by
  have empty {n : M.Domain} (h : ∀ x, ¬ M.mem x n) : ∀ x, ¬ E.mem x (e n) := by
    rintro x hx
    obtain ⟨a,ha,_⟩ := (full n x).mp hx
    exact h a ha
  have succ {i j : M.Domain} (h : M.SuccessorOf j i) : E.SuccessorOf (e j) (e i) :=
    image_successor_l (hEN := ext) e ei full kp.1 h
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨z,hz,zw⟩ := hw.1.1
    exact ⟨e z,empty hz,mem.mpr zw⟩
  · intro x hx
    obtain ⟨n,nw,rfl⟩ := (full ω x).mp hx
    obtain ⟨s,ns,sw⟩ := hw.1.2 n nw
    exact ⟨e s,succ ns,mem.mpr sw⟩
  · intro T hT x hx
    obtain ⟨n,nw,rfl⟩ := (full ω x).mp hx
    have all (n : M.Domain) : M.mem n ω → E.mem (e n) T := by
      induction n using wf.induction with
      | h n ih =>
        intro nw
        rcases SetTheory.Internal.omega_cases_l kp hw nw with hz | ⟨j,jw,ns⟩
        · obtain ⟨z,ez,zT⟩ := hT.1
          have eq := ext.eq_of_same_members (e n) z (fun x => iff_of_false (empty hz x) (ez x))
          exact eq.symm ▸ zT
        · obtain ⟨s,js,sT⟩ := hT.2 (e j) (ih j ns.predecessor_mem jw)
          exact (Structure.SuccessorOf.eq ext (succ ns) js).symm ▸ sT
    exact all n nw

/-- 原有限初段坍缩的实际解释扩张中同时产生两份副本。
    两张图用同一条泛型满射的最早坐标，所需平方界本身是地面集合的检查像。 -/
theorem il_aux_references_l (kp : M.Models KP) (sep : Sep_schema_d M)
 (wf : _root_.WellFounded M.mem)
    {ω θ A X B R : M.Domain} (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (trA : M.TransitiveSet A)
    (θX : M.MemberSubset θ X) (aX : M.MemberSubset A X) (inh : ∃ x, M.mem x X)
    (space : Fseq_space_d (kp_pair_l kp) ω X B) (O : Cond_order_d M B R B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {U : M.Domain → Prop} (g : Generic_d M B R B U) :
    let E := ext_structure_l (il_weak_names_l kp wf B) U
    ∃ (e : M.Domain → E.Domain) (D S j D' S' j' : E.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧ Function.Injective e ∧
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) ∧ E.IsOmega (e ω) ∧ E.IsOrdinal (e θ) ∧
      E.MemberSubset D (e ω) ∧ Wc_iso_d D S (e θ) j ∧
      E.MemberSubset D' (e ω) ∧ Wc_iso_d D' S' (e A) j' := by
  let N := il_weak_names_l kp wf B
  let E := ext_structure_l N U
  have empty : ∃ t, Name_d M B t := by
    obtain ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨e,t,f,emap,ei,full,val,ff,sur,edges⟩ := il_aux_surjection_l kp sep wf hw space order g gb inh
  have ext := ext_extensional_l N U
  have sepE : Sep_schema_d E := val_separation_l kp sep wf (ground_setlike_l M) empty O g
  have pair (x y : E.Domain) : ∃ p, KPair_d E p x y :=
    (kpair_interpretation_l E ext (val_pair_l kp wf (ground_setlike_l M) empty g)).total x y
  have ωO := image_ordinal_l e ei full kp.1 (ext_foundation_l N U) (hw.isOrdinal kp)
  have ωE := il_aux_omega_image_l kp wf ext e ei full hw
  have θE := image_ordinal_l e ei full kp.1 (ext_foundation_l N U) oθ
  have trE (T : M.Domain) (h : M.TransitiveSet T) : E.TransitiveSet (e T) := by
    intro a ha x hx
    obtain ⟨b,hb,rfl⟩ := (full T a).mp ha
    obtain ⟨y,hy,rfl⟩ := (full b x).mp hx
    exact (full T _).mpr ⟨y,h b hb y hy,rfl⟩
  have subE {T : M.Domain} (h : M.MemberSubset T X) : E.MemberSubset (e T) (e X) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (full T x).mp hx
    exact (full X _).mpr ⟨y,h y hy,rfl⟩
  obtain ⟨P,hP⟩ := KP.kprod_exists_l kp ω ω
  have square p : E.mem p (e P) ↔ ∃ i, E.mem i (e ω) ∧ ∃ j, E.mem j (e ω) ∧ KPair_d E p i j := by
    constructor
    · intro hp
      obtain ⟨r,hr,rfl⟩ := (full P p).mp hp
      obtain ⟨i,hi,j,hj,c⟩ := (hP r).mp hr
      exact ⟨e i,(full ω _).mpr ⟨i,hi,rfl⟩,e j,(full ω _).mpr ⟨j,hj,rfl⟩,image_kpair_l e full c⟩
    · rintro ⟨i,hi,j,hj,c⟩
      obtain ⟨a,ha,rfl⟩ := (full ω i).mp hi
      obtain ⟨b,hb,rfl⟩ := (full ω j).mp hj
      obtain ⟨r,rc⟩ := (kp_pair_l kp).total a b
      exact (full P p).mpr ⟨r,(hP r).mpr ⟨a,ha,b,hb,rc⟩,kpair_unique_l E ext (image_kpair_l e full rc) c⟩
  obtain ⟨D,S,j,low,iso,_,_⟩ := wc_numeric_from_surj_l ext sepE pair ωO θE.transitive (subE θX) square ff sur
  obtain ⟨D',S',j',low',iso',_,_⟩ := wc_numeric_from_surj_l ext sepE pair ωO (trE A trA) (subE aX) square ff sur
  exact ⟨e,D,S,j,D',S',j',emap,ei,full,ωE,θE,low,iso,low',iso'⟩

/-- 从任一非空固定秩域和固定参数容器实际生成一座坍缩。
    一次泛型选择足以使两个地面对象同时获得固定坐标。 -/
theorem il_aux_order_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (wf : _root_.WellFounded M.mem)
    {ω θ A : M.Domain} (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ)
    (ne : ∃ x, M.mem x θ) (trA : M.TransitiveSet A) :
    ∃ X B R, M.IsUnionOfTwo X θ A ∧ Fseq_space_d (kp_pair_l kp) ω X B ∧ Cond_order_d M B R B ∧
      (∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) ∧
      ∀ (U : M.Domain → Prop) (_ : Generic_d M B R B U),
        let E := ext_structure_l (il_weak_names_l kp wf B) U
        ∃ (e : M.Domain → E.Domain) (D S j D' S' j' : E.Domain),
          (∀ a, (e a).val = ground_map_l M wf a) ∧ Function.Injective e ∧
          (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) ∧ E.IsOmega (e ω) ∧ E.IsOrdinal (e θ) ∧
          E.MemberSubset D (e ω) ∧ Wc_iso_d D S (e θ) j ∧
          E.MemberSubset D' (e ω) ∧ Wc_iso_d D' S' (e A) j' := by
  obtain ⟨X,hX⟩ := KP.exists_unionOfTwo kp θ A
  obtain ⟨B,R,space,O,order⟩ := wfc_order_l kp (X := X) power hw
  have left x (h : M.mem x θ) := (hX x).mpr (.inl h)
  refine ⟨X,B,R,hX,space,O,order,fun U g => ?_⟩
  exact il_aux_references_l kp sep wf hw oθ trA left (fun x h => (hX x).mpr (.inr h))
    (ne.imp left) space O order g

end YesMetaZFC.SetTheory.Pmax
