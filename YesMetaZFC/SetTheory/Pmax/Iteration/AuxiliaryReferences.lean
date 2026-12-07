import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.SetTheory.Collapse.NumericReference
import YesMetaZFC.Model.Forcing.Extension.WeakOperations
import YesMetaZFC.Model.Forcing.External.ZFCBase
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

section _merged_0_AuxiliaryCollapse
/-! # 弱辅助坍缩的命名泛型满射 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M : Structure.{u}}

/-- 在同一个弱解释扩张里，接受条件的图之并有实际名称。
    逐坐标及逐值稠密性使之成为检查 ω 到旧集合的满射，且每条边保留原条件来源。 -/
theorem il_aux_surjection_l (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {ω X B R b : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l kp) ω X B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {U : M.Domain → Prop} (g : Generic_d M B R B U) (gb : U b) (inh : ∃ x, M.mem x X) :
    let E := ext_structure_l (il_weak_names_l kp wf B) U
    ∃ (e : M.Domain → E.Domain) (t : M.Domain) (f : E.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧ Function.Injective e ∧
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) ∧ Val_d M B U t f.val ∧
      Fn0_d (M := E) (e ω) (e X) f ∧
      (∀ x, E.mem x (e X) → ∃ i, E.mem i (e ω) ∧ Rd_entry_d i x f) ∧
      ∀ i x, Rd_entry_d i x f ↔ ∃ p, U p ∧ ∃ n y, Rd_entry_d n y p ∧ e n = i ∧ e y = x := by
  let N := il_weak_names_l kp wf B
  let E := ext_structure_l N U
  have empty : ∃ t, Name_d M B t := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  have named (Y : SG_set.{u}) : Ext_l N U Y ↔ ∃ t, Val_d M B U t Y :=
    ext_iff_l M wf (ground_setlike_l M) B empty U Y
  obtain_dep ⟨e,emap,ei,full⟩ := il_weak_ground_image_l kp sep wf (g.proper b gb).1 gb
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  obtain_dep ⟨P,cP⟩ := KP.kprod_exists_l kp ω X
  let φ : BinarySchema 0 := {code := .mem 1 0}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => b⟩
  obtain_dep ⟨t,Y,val,read⟩ := check_subset_name_l kp sep wf (A := P) g gb φ ρ
  let f : E.Domain := ⟨Y,(named Y).mpr ⟨t,val⟩⟩
  have type {p} (h : U p) : ∃ n, M.mem n ω ∧ Fn0_d n X p := by
    obtain_dep ⟨n,hn,fn⟩ := (space p).mp (g.proper p h).1
    exact ⟨n,hn,fn0_of_function_l kp fn⟩
  have bounds {p n y} (h : U p) (ny : Rd_entry_d n y p) : M.mem n ω ∧ M.mem y X := by
    obtain_dep ⟨m,hm,fn⟩ := type h
    exact ⟨hw.transitive kp m hm n (fn.bound_l ny).1,(fn.bound_l ny).2⟩
  have spec (x : E.Domain) : E.mem x f ↔ ∃ p, U p ∧ ∃ a, M.mem a p ∧ e a = x := by
    refine (read x.val).trans ⟨?_,?_⟩
    · rintro ⟨a,_,⟨p,hp,ap⟩,ax⟩
      exact ⟨p,hp,a,ap,Subtype.ext ((emap a).trans ax)⟩
    · rintro ⟨p,hp,a,ap,rfl⟩
      obtain_dep ⟨n,hn,fn⟩ := type hp
      obtain_dep ⟨i,hi,y,hy,pair⟩ := fn.1 a ap
      exact ⟨a,(cP a).mpr ⟨i,hw.transitive kp n hn i hi,y,hy,pair⟩,⟨p,hp,ap⟩,(emap a).symm⟩
  have edge (i x : E.Domain) : Rd_entry_d i x f ↔ ∃ p, U p ∧ ∃ n y,
      Rd_entry_d n y p ∧ e n = i ∧ e y = x := by
    constructor
    · rintro ⟨a,pair,h⟩
      obtain_dep ⟨p,hp,c,cp,rfl⟩ := (spec a).mp h
      obtain_dep ⟨n,_,fn⟩ := type hp
      obtain_dep ⟨b,_,d,_,pd⟩ := fn.1 c cp
      have eq := kpair_injective_l E (image_kpair_l e full pd) pair
      exact_pack ⟨p,hp,b,d,⟨c,pd,cp⟩,eq⟩
    · rintro ⟨p,hp,i,x,⟨a,pair,ap⟩,rfl,rfl⟩
      exact ⟨e a,image_kpair_l e full pair,(spec (e a)).mpr ⟨p,hp,a,ap,rfl⟩⟩
  obtain_dep ⟨total,onto⟩ := wfc_generic_total_l kp hw space order sep g inh
  refine_pack ⟨e,t,f,emap,ei,full,val,⟨?_,?_,?_⟩,?_,edge⟩
  · intro a ha
    obtain_dep ⟨p,hp,c,cp,rfl⟩ := (spec a).mp ha
    obtain_dep ⟨n,hn,fn⟩ := type hp
    obtain_dep ⟨i,hi,x,hx,pair⟩ := fn.1 c cp
    exact ⟨e i,mem.mpr (hw.transitive kp n hn i hi),e x,mem.mpr hx,image_kpair_l e full pair⟩
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := (full ω i).mp hi
    obtain_dep ⟨p,hp,y,ny⟩ := total n hn
    exact ⟨e y,mem.mpr (bounds hp ny).2,(edge (e n) (e y)).mpr ⟨p,hp,n,y,ny,rfl,rfl⟩⟩
  · intro i _ x _ y _ ix iy
    obtain_dep ⟨p,hp,n,a,na,rfl,rfl⟩ := (edge i x).mp ix
    obtain_dep ⟨q,hq,m,c,mc,nm,rfl⟩ := (edge (e n) y).mp iy
    have eq := ei nm
    subst m
    obtain_dep ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
    obtain_dep ⟨n,_,fn⟩ := type hr
    have lift {s i j} (h : Entry_d M r s R) : Rd_entry_d i j s → Rd_entry_d i j r :=
      fun ⟨v,pair,vs⟩ => ⟨v,pair,((order r s).mp h).2.2 v vs⟩
    exact congrArg e ((fn0_function_l kp fn).1.2 _ _ _ (lift rp na) (lift rq mc))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (full X y).mp hy
    obtain_dep ⟨p,hp,i,ix⟩ := onto x hx
    exact ⟨e i,mem.mpr (bounds hp ix).1,(edge (e i) (e x)).mpr ⟨p,hp,i,x,ix,rfl,rfl⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AuxiliaryCollapse

section _merged_1_AuxiliaryReferences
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
    obtain_dep ⟨a,ha,_⟩ := (full n x).mp hx
    exact h a ha
  have succ {i j : M.Domain} (h : M.SuccessorOf j i) : E.SuccessorOf (e j) (e i) :=
    image_successor_l (hEN := ext) e ei full kp.1 h
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain_dep ⟨z,hz,zw⟩ := hw.1.1
    exact ⟨e z,empty hz,mem.mpr zw⟩
  · intro x hx
    obtain ⟨n,nw,rfl⟩ := (full ω x).mp hx
    obtain_dep ⟨s,ns,sw⟩ := hw.1.2 n nw
    exact ⟨e s,succ ns,mem.mpr sw⟩
  · intro T hT x hx
    obtain ⟨n,nw,rfl⟩ := (full ω x).mp hx
    have all (n : M.Domain) : M.mem n ω → E.mem (e n) T := by
      induction n using wf.induction with
      | h n ih =>
        intro nw
        rcases SetTheory.Internal.omega_cases_l kp hw nw with hz | ⟨j,jw,ns⟩
        · obtain_dep ⟨z,ez,zT⟩ := hT.1
          have eq := ext.eq_of_same_members (e n) z (fun x => iff_of_false (empty hz x) (ez x))
          exact eq.symm ▸ zT
        · obtain_dep ⟨s,js,sT⟩ := hT.2 (e j) (ih j ns.predecessor_mem jw)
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
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  obtain_dep ⟨b,gb⟩ := g.inhabited
  obtain_dep ⟨e,t,f,emap,ei,full,val,ff,sur,edges⟩ := il_aux_surjection_l kp sep wf hw space order g gb inh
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
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp ω ω
  have square p : E.mem p (e P) ↔ ∃ i, E.mem i (e ω) ∧ ∃ j, E.mem j (e ω) ∧ KPair_d E p i j := by
    constructor
    · intro hp
      obtain ⟨r,hr,rfl⟩ := (full P p).mp hp
      obtain_dep ⟨i,hi,j,hj,c⟩ := (hP r).mp hr
      exact ⟨e i,(full ω _).mpr ⟨i,hi,rfl⟩,e j,(full ω _).mpr ⟨j,hj,rfl⟩,image_kpair_l e full c⟩
    · rintro ⟨i,hi,j,hj,c⟩
      obtain ⟨a,ha,rfl⟩ := (full ω i).mp hi
      obtain ⟨b,hb,rfl⟩ := (full ω j).mp hj
      obtain_dep ⟨r,rc⟩ := (kp_pair_l kp).total a b
      exact (full P p).mpr ⟨r,(hP r).mpr ⟨a,ha,b,hb,rc⟩,kpair_unique_l E ext (image_kpair_l e full rc) c⟩
  obtain_dep ⟨D,S,j,low,iso,_,_⟩ := wc_numeric_from_surj_l ext sepE pair ωO θE.transitive (subE θX) square ff sur
  obtain_dep ⟨D',S',j',low',iso',_,_⟩ := wc_numeric_from_surj_l ext sepE pair ωO (trE A trA) (subE aX) square ff sur
  exact_pack ⟨e,D,S,j,D',S',j',emap,ei,full,ωE,θE,low,iso,low',iso'⟩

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
  obtain_dep ⟨X,hX⟩ := KP.exists_unionOfTwo kp θ A
  obtain_dep ⟨B,R,space,O,order⟩ := wfc_order_l kp (X := X) power hw
  have left x (h : M.mem x θ) := (hX x).mpr (.inl h)
  refine_pack ⟨X,B,R,hX,space,O,order,fun U g => ?_⟩
  exact il_aux_references_l kp sep wf hw oθ trA left (fun x h => (hX x).mpr (.inr h))
    (ne.imp left) space O order g

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AuxiliaryReferences
