import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism
import YesMetaZFC.SetTheory.Pmax.Condition.OrderMove
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative

section _merged_0_OrderLimitRead
/-! # 从原箭图的原子检查与覆盖恢复极限腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 交换且满覆盖的原子锥与前缀的实际直接极限同构。沿此同构读取每一条原腿，
    得到完整内部初等性，包括模型内部的全部公式码。 -/
theorem co_limit_legs_l {ω α T N G d Y S F : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (diag : It_diagram_d I ω α T N G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (target : Smdl_d I d Y S) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I α F)
    (typed : ∀ i f c X R, Rd_entry_d i f F → Rd_entry_d i c N → Smdl_d I c X R →
      M.IsSetInjectionFromTo I f X Y ∧ ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
        (Rd_entry_d x y R ↔ Rd_entry_d a b S))
    (comm : ∀ i j g f h, It_map_d G i j g → Rd_entry_d i f F → Rd_entry_d j h F →
      ∀ x y a, Rd_entry_d x y g → Rd_entry_d y a h → Rd_entry_d x a f)
    (cover : ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f F ∧ Rd_entry_d x y f) :
    ∀ i f c X R, Rd_entry_d i f F → Rd_entry_d i c N → Smdl_d I c X R → Smap_d I ω c d X Y f := by
  obtain_dep ⟨L,A,p,H,R₀,q,c₀,C,V,_,system,elem,quot,model⟩ :=
    it_branch_data_l Z hw diag (co_linear_full_l Z.1 diag.order linear) lim.2.1
  obtain_dep ⟨D,nf⟩ := diag.family_l Z
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.existsE
    (.conj (kpair_m (.bound 4) (.bound 2) (.bound 1))
      (.conj (rd_entry_m (.bound 2) .newest (.bound 5)) (rd_entry_m (.bound 1) (.bound 3) .newest))))) }
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat u y : φ.denote ρ u y ↔ ∃ i x f, KPair_d M u i x ∧ Rd_entry_d i f F ∧ Rd_entry_d x y f := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M Z.1,rd_entry_sat_l Z.1]
    rfl
  have bound {u i x f} (uA : M.mem u A) (tag : KPair_d M u i x) (if₀ : Rd_entry_d i f F) :
      ∃ c X R, Rd_entry_d i c N ∧ Smdl_d I c X R ∧ M.mem x X ∧ M.IsSetInjectionFromTo I f X Y := by
    obtain_dep ⟨c,X,R,ic,m⟩ := diag.model_l Z ((dom i).mpr ⟨f,if₀⟩)
    exact_pack ⟨c,X,R,ic,m,(ep_at_read_l nf ic m.1).mp (system.tags.at_l uA tag),(typed i f c X R if₀ ic m).1⟩
  obtain_dep ⟨r,rf,rs₀⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := Y)
    (fun u uA => by
      obtain_dep ⟨i,x,iα,tag,_⟩ := (system.tags.nodes u).mp uA
      obtain ⟨f,if₀⟩ := (dom i).mp iα
      obtain_dep ⟨_,_,_,_,_,xX,ff⟩ := bound uA tag if₀
      obtain_dep ⟨y,_,xy⟩ := ff.1.2.2 x xX
      exact ⟨y,(sat u y).mpr ⟨i,x,f,tag,if₀,xy⟩⟩)
    (fun u uA y z hy hz => by
      obtain_dep ⟨i,x,f,tag,if₀,xy⟩ := (sat u y).mp hy
      obtain_dep ⟨j,w,g,tag',jg,wz⟩ := (sat u z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      have eq := fn.2 i f g if₀ jg
      obtain_dep ⟨_,_,_,_,_,_,ff⟩ := bound uA tag if₀
      exact ff.1.1.2 x y z xy (eq.symm ▸ wz))
    (fun u y uA hy => by
      obtain_dep ⟨i,x,f,tag,if₀,xy⟩ := (sat u y).mp hy
      obtain_dep ⟨_,_,_,_,_,_,ff⟩ := bound uA tag if₀
      exact ff.1.output_mem_of_pairMember xy)
  have rs u y : Rd_entry_d u y r ↔ M.mem u A ∧
      ∃ i x f, KPair_d M u i x ∧ Rd_entry_d i f F ∧ Rd_entry_d x y f :=
    (rs₀ u y).trans (and_congr_right fun _ => sat u y)
  have val {u i x f y} (uy : Rd_entry_d u y r) (tag : KPair_d M u i x) (if₀ : Rd_entry_d i f F) :
      Rd_entry_d x y f := by
    obtain_dep ⟨_,j,w,g,tag',jg,wy⟩ := (rs u y).mp uy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact fn.2 i g f jg if₀ ▸ wy
  obtain_dep ⟨e,ei,law,rel,_⟩ := di_factor_embedding_l Z (relation := fun a b => Rd_entry_d a b S)
    system.system quot (fn0_of_function_l kp rf) (by
      intro u v a b uv ua vb
      obtain_dep ⟨_,i,x,f,tag,if₀,xa⟩ := (rs u a).mp ua
      obtain_dep ⟨_,j,y,h,tag',jh,yb⟩ := (rs v b).mp vb
      obtain_dep ⟨_,_,g,ij,xy⟩ := (system.arrows u v i j x y tag tag').mp uv
      obtain_dep ⟨_,_,_,_,_,_,ff⟩ := bound (rf.input_mem_of_pairMember ua) tag if₀
      exact ff.1.1.2 x a b xa (comm i j g f h ij if₀ jh x y b xy yb)) (by
      intro u v i a b ui vi ua vb
      obtain_dep ⟨x,tag,_⟩ := system.tags.label_l ui
      obtain_dep ⟨y,tag',_⟩ := system.tags.label_l vi
      obtain ⟨f,if₀⟩ := (dom i).mp (system.tags.projection.bound_l ui).2
      obtain_dep ⟨c,X,R,ic,m,_,_⟩ := bound (rf.input_mem_of_pairMember ua) tag if₀
      obtain_dep ⟨ff,atom⟩ := typed i f c X R if₀ ic m
      have xa := val ua tag if₀
      have yb := val vb tag' if₀
      exact ⟨⟨fun h => rf.1.2 v a b (h ▸ ua) vb,
        fun h => (I).unique ((ff.2 x y b (h ▸ xa) yb) ▸ tag) tag'⟩,
        (system.tags.relation_l tag tag').trans ((and_iff_right (rf.input_mem_of_pairMember ua)).trans
          ((and_iff_right (rf.input_mem_of_pairMember vb)).trans ((ep_rel_read_l nf ic m.1).trans (atom x y a b xa yb))))⟩)
  have bij : M.IsSetBijectionFromTo I e C Y := by
    refine ⟨ei,fun y yY => ?_⟩
    obtain_dep ⟨i,f,x,if₀,xy⟩ := cover y yY
    have iα := (dom i).mpr ⟨f,if₀⟩
    obtain_dep ⟨c,X,R,ic,m⟩ := diag.model_l Z iα
    obtain_dep ⟨u,tag⟩ := (I).total i x
    have xX := (typed i f c X R if₀ ic m).1.1.input_mem_of_pairMember xy
    have uA := (system.tags.nodes u).mpr ⟨i,x,iα,tag,(ep_at_read_l nf ic m.1).mpr xX⟩
    obtain_dep ⟨v,vC,uv⟩ := quot.projection.2.1 u uA
    exact ⟨v,vC,law u v y uv ((rs u y).mpr ⟨uA,i,x,f,tag,if₀,xy⟩)⟩
  have iso := smap_of_iso_l I Z hw model target bij rel
  have via u y : Rd_entry_d u y r ↔ M.mem u A ∧ ∃ v, Rd_entry_d u v q ∧ Rd_entry_d v y e := by
    refine ⟨fun uy => ?_,fun ⟨uA,v,uv,vy⟩ => ?_⟩
    · have uA := rf.input_mem_of_pairMember uy
      obtain_dep ⟨v,_,uv⟩ := quot.projection.2.1 u uA
      exact ⟨uA,v,uv,law u v y uv uy⟩
    · obtain_dep ⟨a,_,ua⟩ := rf.2.2 u uA
      exact (ei.1.1.2 v a y (law u v a uv ua) vy) ▸ ua
  intro i f c X R if₀ ic m
  have iα := (dom i).mpr ⟨f,if₀⟩
  obtain_dep ⟨g,ge,gp⟩ := it_project_elementary_l Z hw diag system elem quot model iso via iα ic m
  have ff := (typed i f c X R if₀ ic m).1.1
  have eq : g = f := Fn0_d.ext_l Z.1 (fn0_of_function_l kp ge.1.1) (fn0_of_function_l kp ff) (by
    intro x xX
    obtain_dep ⟨y,_,xy⟩ := ge.1.1.2.2 x xX
    obtain_dep ⟨u,tag,uy⟩ := (gp.2 x y).mp xy
    exact ⟨y,xy,val uy tag if₀⟩)
  exact eq ▸ ge

end YesMetaZFC.SetTheory.Pmax
end _merged_0_OrderLimitRead

section _merged_1_OrderRead
/-! # 运输后从同一组集合图恢复全长迭代 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

set_predicate Co_read_end_d / co_read_end_m (ω N G j) in M using Z, Z.1, I :=
  ⟪∀ i f c X R d Y S, It_map_d(G,i,j,f) → rd_entry0_sat_l(i,c,N) → rd_entry0_sat_l(j,d,N) →
    Smdl_d(c,X,R) → Smdl_d(d,Y,S) → smap_sat_l(ω,c,d,X,Y,f)⟫

/-- 归纳于背景模型内部序数。后继读原泛型图，极限用原图的覆盖识别规范商。 -/
theorem co_history_eval_read_l {ω α T N G H B z c₀ X₀ R₀ κ J P : M.Domain}
    (hw : M.IsOmega ω) (zc : Rd_entry_d z c₀ N) (root : Co_row_d Z ω c₀ X₀ R₀ κ J P)
    (cert : Co_history_eval0_d B α T N G H z κ J) :
    It_diagram_d I ω α T N G ∧ (∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) ∧
      Il_input_successors_d Z ω α N G z κ J H ∧ Il_input_limits_d Z α N G := by
  obtain_dep ⟨⟨tree,q,g,_,ids,comp⟩,members,atoms,filters,succ,lim₀⟩ := cert
  obtain_dep ⟨order,lin⟩ := (il_linear0_iff_l Z.1).mp tree
  have qf := fn0_function_l kp q
  have gf := fn0_function_l kp g
  have limits := (il_input_limits0_iff_l Z).mp lim₀
  have edge {i j f} (ij : It_map_d G i j f) : Rd_entry_d i j T := by
    obtain_dep ⟨p,tag,pf⟩ := ij
    exact ⟨p,tag,(g.bound_l pf).1⟩
  have fB {i j f} (ij : It_map_d G i j f) : M.mem f B := by
    obtain_dep ⟨p,_,pf⟩ := ij
    exact (g.bound_l pf).2
  have map {i j} (ij : Rd_entry_d i j T) : ∃ f, It_map_d G i j f := by
    obtain_dep ⟨p,tag,pT⟩ := ij
    obtain_dep ⟨f,pf⟩ := (gf.2.1 p).mp pT
    exact ⟨f,p,tag,pf⟩
  have unique {i j f h} (ij : It_map_d G i j f) (ij' : It_map_d G i j h) : f = h := by
    obtain_dep ⟨p,tag,pf⟩ := ij
    obtain_dep ⟨r,tag',rh⟩ := ij'
    exact gf.1.2 p f h pf (kpair_unique_l M Z.1 tag' tag ▸ rh)
  have chart {i c} (ic : Rd_entry_d i c N) :
      ∃ X R, M.mem X B ∧ M.mem R B ∧ Co_member0_d c X R ∧ M.MemberSubset X B := by
    obtain_dep ⟨X,xB,R,rB,m,sub⟩ := members i (q.bound_l ic).1 c (q.bound_l ic).2 ic
    exact_pack ⟨X,R,xB,rB,m,sub⟩
  have models i c (ic : Rd_entry_d i c N) : ∃ X R, Smdl_d I c X R := by
    obtain_dep ⟨X,R,_,_,m,_⟩ := chart ic
    exact ⟨X,R,((co_member0_iff_l kp).mp m).2.1⟩
  have atomic {i j f c X R d Y S} (ij : It_map_d G i j f) (ic : Rd_entry_d i c N) (jd : Rd_entry_d j d N)
      (src : Smdl_d I c X R) (dst : Smdl_d I d Y S) :
      M.IsSetInjectionFromTo I f X Y ∧ (M.MemberSubset X B ∧ M.MemberSubset Y B) ∧
      ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (Rd_entry_d x y R ↔ Rd_entry_d a b S) := by
    obtain_dep ⟨U,V,uB,vB,m,subX⟩ := chart ic
    obtain_dep ⟨W,L,wB,lB,n,subY⟩ := chart jd
    obtain_dep ⟨_,sm⟩ := (co_member0_iff_l kp).mp m
    obtain_dep ⟨_,sn⟩ := (co_member0_iff_l kp).mp n
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I src sm.1
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst sn.1
    have bi := q.bound_l ic
    have bj := q.bound_l jd
    obtain_dep ⟨ff,ab⟩ := atoms i bi.1 j bj.1 c bi.2 X uB R vB d bj.2 Y wB S lB f (fB ij)
      ic m jd n (it_map0_iff_l.mpr ij)
    have read x y a b (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) :=
      ab x (ff.bound_l xa).1 y (ff.bound_l yb).1 a (ff.bound_l xa).2 b (ff.bound_l yb).2 xa yb
    refine ⟨⟨fn0_function_l kp ff,fun x y a xa ya => (read x y a a xa ya).1.mpr rfl⟩,⟨subX,subY⟩,?_⟩
    intro x y a b xa yb
    exact (sm.2 x y).trans ((and_iff_right (ff.bound_l xa).1).trans ((and_iff_right (ff.bound_l yb).1).trans
      ((read x y a b xa yb).2.trans (((sn.2 a b).trans
        ((and_iff_right (ff.bound_l xa).2).trans (and_iff_right (ff.bound_l yb).2))).symm))))
  have entry_bounds {i j f x y} (ij : It_map_d G i j f) (xy : Rd_entry_d x y f) : M.mem x B ∧ M.mem y B := by
    obtain ⟨iα,jα⟩ := order.bound i j (edge ij)
    obtain_dep ⟨c,ic⟩ := (qf.2.1 i).mp iα
    obtain_dep ⟨d,jd⟩ := (qf.2.1 j).mp jα
    obtain_dep ⟨X,R,src⟩ := models i c ic
    obtain_dep ⟨Y,S,dst⟩ := models j d jd
    obtain_dep ⟨ff,⟨subX,subY⟩,_⟩ := atomic ij ic jd src dst
    exact ⟨subX x (ff.1.input_mem_of_pairMember xy),subY y (ff.1.output_mem_of_pairMember xy)⟩
  have ident i f (ii : It_map_d G i i f) x y (xy : Rd_entry_d x y f) : x = y :=
    ids i (order.bound i i (edge ii)).1 f (fB ii) (it_map0_iff_l.mpr ii)
      x (entry_bounds ii xy).1 y (entry_bounds ii xy).2 xy
  have compose i j k f g h (ij : It_map_d G i j f) (jk : It_map_d G j k g) (ik : It_map_d G i k h)
      x y v (xy : Rd_entry_d x y f) (yv : Rd_entry_d y v g) : Rd_entry_d x v h :=
    comp i (order.bound i j (edge ij)).1 j (order.bound i j (edge ij)).2 k (order.bound j k (edge jk)).2
      f (fB ij) g (fB jk) h (fB ik) (it_map0_iff_l.mpr ij) (it_map0_iff_l.mpr jk) (it_map0_iff_l.mpr ik)
      x (entry_bounds ij xy).1 y (entry_bounds ij xy).2 v (entry_bounds jk yv).2 xy yv
  have successor {i k} (iα : M.mem i α) (sk : M.SuccessorOf i k) (prior : Co_read_end_d Z ω N G k) :
      (∃ c X R d Y S f, Rd_entry_d k c N ∧ Rd_entry_d i d N ∧ Smdl_d I c X R ∧ Smdl_d I d Y S ∧
        It_map_d G k i f ∧ Smap_d I ω c d X Y f) ∧ ∃ U, Rd_entry_d i U H ∧
        ∀ p a L c X R d Y S f, It_map_d G z k p → Rd_entry_d κ a p → Rd_entry_d J L p →
          Rd_entry_d k c N → Smdl_d I c X R → Rd_entry_d i d N → Smdl_d I d Y S → It_map_d G k i f →
          Il_succ_d I ω c X R a L U d Y S f := by
    obtain_dep ⟨c,_,X,_,R,_,d,_,Y,_,S,_,p,_,f,_,a,_,L,_,U,_,kc,m,id₀,n,zp,kf,ka,jL,iu,gen,check⟩ :=
      succ i iα k sk.predecessor_mem sk
    have zp := it_map0_iff_l.mp zp
    have kf := it_map0_iff_l.mp kf
    obtain_dep ⟨trX,sx⟩ := (co_member0_iff_l kp).mp m
    have sy := ((co_member0_iff_l kp).mp n).2
    have e := prior z p c₀ X₀ R₀ c X R zp zc kc root.model.1 sx.1
    obtain_dep ⟨a',L',_,ka',jL',_,row⟩ := root.image_l Z hw trX sx e
    have ea := e.1.1.1.2 κ a' a ka' ka
    have eL := e.1.1.1.2 J L' L jL' jL
    subst a' L'
    obtain_dep ⟨q,_,generic⟩ := gen
    have step := co_succ_graph_read_l Z hw row sy generic check
    refine ⟨⟨c,X,R,d,Y,S,f,kc,id₀,sx.1,sy.1,kf,(step.arrow_l Z).2⟩,
      U,iu,fun p' a' L' c' X' R' d' Y' S' f' zp' ka' jL' kc' sx' id' sy' kf' => ?_⟩
    have ep := unique zp zp'
    have ef := unique kf kf'
    have ec := qf.1.2 k c c' kc kc'
    have ed := qf.1.2 i d d' id₀ id'
    subst p' f' c' d'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sx' sx.1
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sy' sy.1
    have ea := e.1.1.1.2 κ a a' ka ka'
    have eL := e.1.1.1.2 J L L' jL jL'
    subst a' L'
    exact step
  have all j : Co_read_end_d Z ω N G j := by
    let φ : UnarySchema 3 := {code := closedₛ co_read_end_m (.bound 1) (.bound 2) (.bound 3) .newest}
    let ρ : Env M 3 := ⟨fun i => [ω,N,G].get i,fun _ => ω⟩
    have sat j : φ.denote ρ j ↔ Co_read_end_d Z ω N G j := readₛ co_read_end_sat_l Z ..
    apply (sat j).mp (ZF.mem_ind_l M Z I φ ρ ?_ j)
    intro j ih
    apply (sat j).mpr
    intro i f c X R d Y S ij ic jd src dst
    have jα := (order.bound i j (edge ij)).2
    rcases order.forward i j (edge ij) with rfl | lt
    · have eq := qf.1.2 i c d ic jd
      subst d
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I src dst
      obtain_dep ⟨e,em,es⟩ := smap_identity_l I Z (c := c) (X := X) hw
      have fn := (atomic ij ic jd src dst).1.1
      have eq := Fn0_d.ext_l Z.1 (fn0_of_function_l kp fn) (fn0_of_function_l kp em.1.1) (fun x xX => by
        obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xX
        exact ⟨y,xy,(es x y).mpr ⟨xX,ident i f ij x y xy⟩⟩)
      exact eq.symm ▸ em
    rcases (order.ordinal.mem jα).classify Z.1 with empty | ⟨k,_,sk⟩ | lim
    · exact (empty i lt).elim
    · have kj := sk.predecessor_mem
      have kα := order.ordinal.transitive j jα k kj
      have prior := (sat k).mp (ih k kj)
      obtain_dep ⟨⟨b₀,A,R',d',_,_,h,kc,jd',sx,sy,kh,next⟩,_⟩ := successor jα sk prior
      have eq := qf.1.2 j d' d jd' jd
      subst d'
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I dst sy
      rcases (sk i).mp lt with ik | eq
      · obtain_dep ⟨v,iv⟩ := map (lin i k kα ik)
        have before := prior i v c X R b₀ A R' iv ic kc src sx
        obtain_dep ⟨u,um,us⟩ := smap_comp_l I Z before next
        have ff := (atomic ij ic jd src dst).1.1
        have eq := Fn0_d.ext_l Z.1 (fn0_of_function_l kp um.1.1) (fn0_of_function_l kp ff) (fun x xX => by
          obtain_dep ⟨y,_,xy⟩ := before.1.1.2.2 x xX
          obtain_dep ⟨z,_,yz⟩ := next.1.1.2.2 y (before.1.1.output_mem_of_pairMember xy)
          exact ⟨z,(us x z).mpr ⟨xX,y,xy,yz⟩,compose i k j v h f iv kh ij x y z xy yz⟩)
        exact eq ▸ um
      · have e := Z.1.eq_of_same_members i k eq
        subst i
        have ec := qf.1.2 k b₀ c kc ic
        subst c
        obtain ⟨rfl,rfl⟩ := smdl_unique_l I sx src
        exact unique kh ij ▸ next
    · have inside := order.ordinal.transitive j jα
      obtain_dep ⟨T',ord',sub,or'⟩ := il_order_prefix_l Z order lim.1 inside
      obtain_dep ⟨N',nf,nd,_,nr⟩ := il_table_prefix_l Z qf.1 qf.2.1 inside
      obtain_dep ⟨G',gf',gd,_,gr⟩ := il_table_prefix_l Z gf.1 gf.2.1 sub
      have arr k l v : It_map_d G' k l v ↔ M.mem l j ∧ It_map_d G k l v := by
        refine ⟨fun ⟨p,tag,pv⟩ => ?_,fun ⟨lj,kv⟩ => ?_⟩
        · obtain_dep ⟨hp,hv⟩ := (gr p v).mp pv
          exact ⟨((or' k l).mp ⟨p,tag,hp⟩).2,p,tag,hv⟩
        · obtain_dep ⟨p,tag,pv⟩ := kv
          obtain_dep ⟨r,tag',hr⟩ := (or' k l).mpr ⟨edge ⟨p,tag,pv⟩,lj⟩
          exact ⟨p,tag,(gr p v).mpr ⟨kpair_unique_l M Z.1 tag' tag ▸ hr,pv⟩⟩
      have pre : It_diagram_d I ω j T' N' G' :=
        ⟨ord',nf,nd,fun k a ka => models k a ((nr k a).mp ka).2,gf',gd,
          fun k l v a A U b D V kv ka lb sa sb => by
            obtain_dep ⟨lj,orig⟩ := (arr k l v).mp kv
            exact (sat l).mp (ih l lj) k v a A U b D V orig ((nr k a).mp ka).2 ((nr l b).mp lb).2 sa sb,
          fun k v kv => ident k v ((arr k k v).mp kv).2,
          fun k l m v u w kl lm km => compose k l m v u w
            ((arr k l v).mp kl).2 ((arr l m u).mp lm).2 ((arr k m w).mp km).2⟩
      let ψ : BinarySchema 2 := {code := closedₛ it_map_m (.bound 2) (.bound 1) (.bound 3) .newest}
      let η : Env M 2 := ⟨Fin.cases G (fun _ => j),fun _ => G⟩
      have read k v : ψ.denote η k v ↔ It_map_d G k j v := by
        simp only [ψ,schema_eval,it_map_sat_l Z.1]
        rfl
      obtain_dep ⟨F,fn,rows⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := j) (target := B)
        (fun k kj => (map (lin k j jα kj)).imp fun v hv => (read k v).mpr hv)
        (fun k _ v w hv hw₀ => unique ((read k v).mp hv) ((read k w).mp hw₀))
        (fun k v _ hv => fB ((read k v).mp hv))
      have leg k v : Rd_entry_d k v F ↔ M.mem k j ∧ It_map_d G k j v :=
        (rows k v).trans (and_congr_right fun _ => read k v)
      exact co_limit_legs_l Z hw lim pre (fun k l lj kl => (or' k l).mpr ⟨lin k l (inside l lj) kl,lj⟩)
        dst fn.1 fn.2.1 (fun k v b D V kv kb sm => by
          obtain_dep ⟨inj,_,atom⟩ := atomic ((leg k v).mp kv).2 ((nr k b).mp kb).2 jd sm dst
          exact ⟨inj,atom⟩)
        (fun k l v u w kl ku lw => compose k l j v w u ((arr k l v).mp kl).2 ((leg l w).mp lw).2 ((leg k u).mp ku).2)
        (fun y yY => by
          obtain_dep ⟨k,kj,v,x,kv,xy⟩ := limits j d Y S jα lim jd dst y yY
          exact ⟨k,v,x,(leg k v).mpr ⟨kj,kv⟩,xy⟩)
        i f c X R ((leg i f).mpr ⟨lt,ij⟩) ((nr i c).mpr ⟨lt,ic⟩) src
  exact ⟨⟨order,qf.1,qf.2.1,models,gf.1,gf.2.1,fun i j => all j i,ident,compose⟩,lin,
    ⟨filters.function_l kp,fun i k iα sk => (successor iα sk (all k)).2⟩,limits⟩

/-- 原有界档案同时保存传递载体与滤子索引，可直接恢复整份传递历史。 -/
theorem co_history_eval_transitive_l {ω α T N G H B z c X R κ J P : M.Domain}
    (hw : M.IsOmega ω) (zc : Rd_entry_d z c N) (root : Co_row_d Z ω c X R κ J P)
    (cert : Co_history_eval0_d B α T N G H z κ J) :
    Co_trans_history_d Z ω z c κ J α T N G H := by
  obtain_dep ⟨diag,linear,steps,limits⟩ := co_history_eval_read_l Z hw zc root cert
  refine_pack ⟨diag,linear,zc,?_,steps,limits,fun _ _ h => cert.2.2.2.1.index_l h⟩
  intro i hi
  obtain_dep ⟨a,ia⟩ := (diag.model_domain i).mp hi
  obtain_dep ⟨Y,_,S,_,record,_⟩ := cert.2.1 i hi a (cert.1.2.1.bound_l ia).2 ia
  exact ⟨a,Y,S,ia,(co_member0_iff_l kp).mp record⟩

/-- 回收有界检查后，由同一份档案读出原严格加强。 -/
theorem co_strength_checked_read_l {ω Ω z p r P₀ : M.Domain} (hw : M.IsOmega ω)
    (P : Co_pmax_condition_d Z ω Ω z p) (R : Co_pmax_condition_d Z ω Ω z r)
    (row : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀) {w : Fin 19 → M.Domain}
    (inside : ∀ i, M.mem (w i) R.D) (counted : Kh_counted_in_d R.D ω p)
    (cert : Co_strength_check0_d w)
    (hz : w 6 = z) (hκ : w 7 = P.k.val) (hJ : w 8 = P.J.val) (hc : w 9 = P.c)
    (ha : w 16 = P.a.val) (hb : w 17 = R.a.val)
    (trace : Co_ns_trace0_d (w 15) (w 12) R.J.val) : Co_pmax_lt_d Z P R := by
  obtain_dep ⟨history,last,init,tip,member,arrow,ideal,param,_⟩ := cert
  change Co_history_eval0_d (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) at history
  change Rd_entry_d (w 6) (w 9) (w 3) at init
  change It_map0_d (w 4) (w 6) (w 10) (w 14) at arrow
  change Rd_entry_d (w 8) (w 15) (w 14) at ideal
  change Rd_entry_d (w 16) (w 17) (w 14) at param
  rw [hz,hκ,hJ] at history
  rw [hz,hc] at init
  rw [hz] at arrow
  rw [hJ] at ideal
  rw [ha,hb] at param
  obtain_dep ⟨diag,linear,steps,limits⟩ := co_history_eval_read_l Z hw init row history
  obtain_dep ⟨tr,sm⟩ := (co_member0_iff_l kp).mp member
  exact_pack ⟨counted,w 1,w 2,w 3,w 4,w 5,w 10,w 11,w 12,w 13,w 14,w 15,last,diag,linear,init,steps,limits,
    tip,tr,sm,it_map0_iff_l.mp arrow,inside 14,inside 12,param,ideal,trace⟩

/-- 两次严格加强的复合仍由上方模型内的一份实际迭代见证。 -/
theorem co_pmax_lt_trans_of_row_l (CM : M.Models ZFC) {ω Ω z p q r P₀ : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (R : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z r)
    (row : Co_row_d (ZFC.models_zf_l CM) ω P.c P.D P.R P.k.val P.J.val P₀)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) (qr : Co_pmax_lt_d (ZFC.models_zf_l CM) Q R) :
    Co_pmax_lt_d (ZFC.models_zf_l CM) P R := by
  obtain_dep ⟨w,inside,counted,cert,hz,hκ,hJ,hc,ha,hb,trace,_⟩ := co_strength_check_move_l CM hw zero P Q R row pq qr
  exact co_strength_checked_read_l (ZFC.models_zf_l CM) hw P R row inside counted cert hz hκ hJ hc ha hb trace

/-- 良基背景中的任意条件直接给出严格加强传递性。 -/
theorem co_pmax_lt_trans_l (CM : M.Models ZFC) {ω Ω z p q r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z p)
    (Q : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z q)
    (R : Co_pmax_condition_d (ZFC.models_zf_l CM) ω Ω z r)
    (pq : Co_pmax_lt_d (ZFC.models_zf_l CM) P Q) (qr : Co_pmax_lt_d (ZFC.models_zf_l CM) Q R) :
    Co_pmax_lt_d (ZFC.models_zf_l CM) P R :=
  (P.row_l (ZFC.models_zf_l CM) wf hw).elim fun _ row => co_pmax_lt_trans_of_row_l CM hw zero P Q R row pq qr

end YesMetaZFC.SetTheory.Pmax
end _merged_1_OrderRead
