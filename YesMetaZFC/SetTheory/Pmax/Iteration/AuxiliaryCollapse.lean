import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import YesMetaZFC.SetTheory.Ideal.WeakWellFounded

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
    obtain ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  have named (Y : SG_set.{u}) : Ext_l N U Y ↔ ∃ t, Val_d M B U t Y :=
    ext_iff_l M wf (ground_setlike_l M) B empty U Y
  obtain ⟨e,emap,ei,full⟩ := il_weak_ground_image_l kp sep wf (g.proper b gb).1 gb
  have mem {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei full
  obtain ⟨P,cP⟩ := KP.kprod_exists_l kp ω X
  let φ : BinarySchema 0 := {body := .mem (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => b⟩
  obtain ⟨t,Y,val,read⟩ := check_subset_name_l kp sep wf (A := P) g gb φ ρ
  let f : E.Domain := ⟨Y,(named Y).mpr ⟨t,val⟩⟩
  have type {p} (h : U p) : ∃ n, M.mem n ω ∧ Fn0_d n X p := by
    obtain ⟨n,hn,fn⟩ := (space p).mp (g.proper p h).1
    exact ⟨n,hn,fn0_of_function_l kp fn⟩
  have bounds {p n y} (h : U p) (ny : Rd_entry_d n y p) : M.mem n ω ∧ M.mem y X := by
    obtain ⟨m,hm,fn⟩ := type h
    exact ⟨hw.transitive kp m hm n (fn.bound_l ny).1,(fn.bound_l ny).2⟩
  have spec (x : E.Domain) : E.mem x f ↔ ∃ p, U p ∧ ∃ a, M.mem a p ∧ e a = x := by
    refine (read x.val).trans ⟨?_,?_⟩
    · rintro ⟨a,_,⟨p,hp,ap⟩,ax⟩
      exact ⟨p,hp,a,ap,Subtype.ext ((emap a).trans ax)⟩
    · rintro ⟨p,hp,a,ap,rfl⟩
      obtain ⟨n,hn,fn⟩ := type hp
      obtain ⟨i,hi,y,hy,pair⟩ := fn.1 a ap
      exact ⟨a,(cP a).mpr ⟨i,hw.transitive kp n hn i hi,y,hy,pair⟩,⟨p,hp,ap⟩,(emap a).symm⟩
  have edge (i x : E.Domain) : Rd_entry_d i x f ↔ ∃ p, U p ∧ ∃ n y,
      Rd_entry_d n y p ∧ e n = i ∧ e y = x := by
    constructor
    · rintro ⟨a,pair,h⟩
      obtain ⟨p,hp,c,cp,rfl⟩ := (spec a).mp h
      obtain ⟨n,_,fn⟩ := type hp
      obtain ⟨b,_,d,_,pd⟩ := fn.1 c cp
      have eq := kpair_injective_l E (image_kpair_l e full pd) pair
      exact ⟨p,hp,b,d,⟨c,pd,cp⟩,eq⟩
    · rintro ⟨p,hp,i,x,⟨a,pair,ap⟩,rfl,rfl⟩
      exact ⟨e a,image_kpair_l e full pair,(spec (e a)).mpr ⟨p,hp,a,ap,rfl⟩⟩
  obtain ⟨total,onto⟩ := wfc_generic_total_l kp hw space order sep g inh
  refine ⟨e,t,f,emap,ei,full,val,⟨?_,?_,?_⟩,?_,edge⟩
  · intro a ha
    obtain ⟨p,hp,c,cp,rfl⟩ := (spec a).mp ha
    obtain ⟨n,hn,fn⟩ := type hp
    obtain ⟨i,hi,x,hx,pair⟩ := fn.1 c cp
    exact ⟨e i,mem.mpr (hw.transitive kp n hn i hi),e x,mem.mpr hx,image_kpair_l e full pair⟩
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := (full ω i).mp hi
    obtain ⟨p,hp,y,ny⟩ := total n hn
    exact ⟨e y,mem.mpr (bounds hp ny).2,(edge (e n) (e y)).mpr ⟨p,hp,n,y,ny,rfl,rfl⟩⟩
  · intro i _ x _ y _ ix iy
    obtain ⟨p,hp,n,a,na,rfl,rfl⟩ := (edge i x).mp ix
    obtain ⟨q,hq,m,c,mc,nm,rfl⟩ := (edge (e n) y).mp iy
    have eq := ei nm
    subst m
    obtain ⟨r,hr,rp,rq⟩ := g.directed p q hp hq
    obtain ⟨n,_,fn⟩ := type hr
    have lift {s i j} (h : Entry_d M r s R) : Rd_entry_d i j s → Rd_entry_d i j r :=
      fun ⟨v,pair,vs⟩ => ⟨v,pair,((order r s).mp h).2.2 v vs⟩
    exact congrArg e ((fn0_function_l kp fn).1.2 _ _ _ (lift rp na) (lift rq mc))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (full X y).mp hy
    obtain ⟨p,hp,i,ix⟩ := onto x hx
    exact ⟨e i,mem.mpr (bounds hp ix).1,(edge (e i) (e x)).mpr ⟨p,hp,i,x,ix,rfl,rfl⟩⟩

end YesMetaZFC.SetTheory.Pmax
