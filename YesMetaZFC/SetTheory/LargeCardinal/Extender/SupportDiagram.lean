import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower

/-! # 直极限代表与有限支撑名字
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S d f f' g g' P i x y a b r A V n z t : M.Domain}
variable {h H D F q p u v w m E E' B J L s T U W x' y' m' n' : M.Domain}
variable {O C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (sys : Ep_system_d I ω d L X R F J O B A p T S)
    (lim : Di_limit_d A p T S q C W)
include Z sys lim

/-- 把代表送到任意包含原支撑的分量。过渡图保证新旧代表在直极限中相等，
拉回等式保证其逐点解释与原名字相同。 -/
theoremₛ Ep_repr_d.lift_name_l (rep : Ep_repr_d q a f E)
    (word : Rd_triple_d u m a f) (mw : M.mem m ω) (am : Fn0_d m L a)
    (nw : M.mem n ω) (inj : Co_inj0_d n L c) (ac : Eg_sub_d (M := M) a c) :
    ∃ g, Ep_repr_d q c g E ∧ ∀ e t, Fn0_d L d e → Cp0_d n L d c e t →
      ∀ x, Ew_value_d d L u e x ↔ Rd_entry_d t x g := by
  haveₛ⟨r,fr,rc⟩ := ac.map_l Z am inj
  have cj := (sys.indices c).mpr ⟨n,nw,inj.1,((co_inj0_iff_l k).mp inj).2⟩
  have step := (sys.order_spec a c).mpr ⟨rep.index_l Z sys lim,cj,r,m,n,mw,nw,fr,inj.1,rc⟩
  haveₛ⟨v,H,vh,fh,ve⟩ := rep
  have va := (sys.index _ _ _ vh).mpr (lim.projection.bound_l ve).1
  haveₛ⟨w,wc,vw⟩ := sys.diagram.total _ _ _ va step
  haveₛ⟨P,wp,_⟩ := sys.toEp_graph_d.label_l wc
  haveₛ⟨m',n',h,g,_,_,hh,cn,hc,gp,pull⟩ := sys.representatives _ _ _ _ _ _ vh wp vw f fh
  obtain rfl := cn.domain_eq_l Z.1 inj.1
  obtain rfl := hc.1.domain_eq_l Z.1 am
  haveₛ⟨E',_,we⟩ := lim.projection.2.1 w (sys.projection.bound_l wc).1
  obtain rfl := lim.commute_l sys.diagram vw ve we
  refine ⟨g,⟨w,P,wp,gp,we⟩,fun e t fe ce x => ?_⟩
  haveₛ⟨s,hs⟩ := cp0_exists_l k hh ce.1
  have aes := Cp0_d.assoc_l cn hh hc fe ce hs
  rw [Ew_value_d.read_l word, pull.2.2 t s ce.1 hs x]
  refine ⟨?_,fun sx => ⟨s,aes,sx⟩⟩
  rintro ⟨s',aes',sx⟩
  exact cp0_unique_l Z.1 am fe aes' aes ▸ sx

variable (family : Em_source_d ω d L X F)
include family

/-- 名字的统一读法。临界点、测度与支撑图均取自同一实际直系。 -/
theoremₛ Ep_repr_d.name_l (rep : Ep_repr_d q a f E) (word : Rd_triple_d u n a f)
    (arity : Fn0_d n L a) : Eg_word_d ω X d L X u := by
  haveₛ⟨fx,m,mw,ha,fun'⟩ := rep.source_l Z family sys lim
  obtain rfl := arity.domain_eq_l Z.1 ha
  haveₛ⟨r,_,ra,inj⟩ := (sys.indices a).mp (rep.index_l Z sys lim)
  obtain rfl := ra.domain_eq_l Z.1 ha
  exact ⟨_,a,f,word,mw,(co_inj0_iff_l k).mpr ⟨fn0_function_l k ha,inj⟩,fx,fun'⟩

set_predicate Ew_class_d / ew_class_m (ω L q u E) in M using (Extensional M) :=
  ⟪∃ n a f, rd_triple0_sat_l(u,n,a,f) ∧ n ∈ ω ∧ Fn0_d(n,L,a) ∧ Ep_repr_d(q,a,f,E)⟫

variable (base : Ew_source_d k ω d L X F) (model : Smem_d I z X R)
include base model
omit family in
/-- 名字的相等与隶属均由直极限读出。正向在两个名字的共同支撑上读原子；
反向还要并入见证正集的支撑，再把每个元组延拓为完整赋值。 -/
theoremₛ Ew_class_d.compare_l (hw : M.IsOmega ω)
    (left : Ew_class_d ω L q u E) (right : Ew_class_d ω L q v H) (o : Bool) :
    (if o then E = H else Rd_entry_d E H W) ↔ Ew_cmp_d o ω d L F u v := by
  haveₛ⟨m,a,f,uf,mw,am,fe⟩ := left
  haveₛ⟨n,b,g,vg,nw,bn,gh⟩ := right
  have family' := base.measures
  have node := fe.name_l Z sys lim family' uf am
  have node' := gh.name_l Z sys lim family' vg bn
  let φ := fun e => ∀ x y, Ew_value_d d L u e x → Ew_value_d d L v e y →
    if o then x = y else M.mem x y
  have at_support r c U (rw : M.mem r ω) (inj : Co_inj0_d r L c)
      (ac : Eg_sub_d (M := M) a c) (bc : Eg_sub_d (M := M) b c) (cu : Rd_entry_d c U F) :
      (if o then E = H else Rd_entry_d E H W) ↔ ∃ P, M.mem P U ∧ Ew_forces_d d L r c P φ := by
    haveₛ⟨f',f'e,eval⟩ := fe.lift_name_l Z sys lim uf mw am rw inj ac
    haveₛ⟨g',g'h,eval'⟩ := gh.lift_name_l Z sys lim vg nw bn rw inj bc
    have atoms := ep_repr_atoms_l Z family' sys lim cu f'e g'h
    have read : (if o then E = H else Rd_entry_d E H W) ↔
        ∃ P, M.mem P U ∧ ∀ t, M.mem t P → Rp_atom_d I o X R f' g' t := by
      cases o
      · exact atoms.2
      · exact atoms.1.trans (rp_atom_eq_l I).symm
    rw [read]
    constructor
    · rintro ⟨P,pu,check⟩
      refine ⟨P,pu,fun e he t ct tp x y ux vy => ?_⟩
      haveₛ⟨x',_,y',_,tx,ty,rel⟩ := check t tp
      obtain rfl := node.unique_l k he ux ((eval _ _ he ct _).mpr tx)
      obtain rfl := node'.unique_l k he vy ((eval' _ _ he ct _).mpr ty)
      cases o
      · exact ((model.2 _ _).mp rel).2.2
      · exact rel
    rintro ⟨P,pu,force⟩
    haveₛ⟨l,D,_,cl,sp,ultra⟩ := family'.measure _ _ cu
    obtain rfl := cl.domain_eq_l Z.1 inj.1
    refine ⟨P,pu,fun t tp => ?_⟩
    haveₛ⟨e,he,ct⟩ := ew_extend_l Z base.nonempty inj ((sp _).mp (ultra.base.bounds _ pu _ tp))
    haveₛ⟨x,xx,ux,_⟩ := node.value_l k he
    haveₛ⟨y,yx,vy,_⟩ := node'.value_l k he
    refine ⟨x,xx,y,yx,(eval _ _ he ct _).mp ux,(eval' _ _ he ct _).mp vy,?_⟩
    have hxy := force _ he _ ct tp _ _ ux vy
    cases o
    · exact (model.2 _ _).mpr ⟨xx,yx,hxy⟩
    · exact hxy
  haveₛ⟨r,c,rw,inj,ac,bc⟩ := eg_joint_l Z hw mw nw am bn
  rw [ew_cmp_iff_l]
  constructor
  · intro h
    haveₛ⟨U,cu⟩ := family'.total _ _ rw inj.1
    haveₛ⟨P,pu,force⟩ := (at_support _ _ _ rw inj ac bc cu).mp h
    exact ⟨r,c,U,P,rw,inj,cu,pu,force⟩
  rintro ⟨i,t,U,P,iw,key,tu,pu,force⟩
  haveₛ⟨s,h,sw,tag,ch,th⟩ := eg_joint_l Z hw rw iw inj.1 key.1
  haveₛ⟨V,hv⟩ := family'.total _ _ sw tag.1
  exact (at_support _ _ _ sw tag (ac.trans_l ch) (bc.trans_l ch) hv).mpr
    (Ew_forces_d.pull_l Z base iw sw key tag th tu hv pu force)

end YesMetaZFC.SetTheory.LargeCardinal
