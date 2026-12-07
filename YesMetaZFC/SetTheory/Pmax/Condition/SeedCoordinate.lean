import YesMetaZFC.SetTheory.Pmax.Condition.SeedGeneric
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationApplication

/-! # 正规商超幂的恒等坐标与正集读回 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 点态落入 κ 的实际函数在源内限制为到 κ 的函数。 -/
private theorem co_restrict_inside_l {D c R κ A f : M.Domain} (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (κD : M.mem κ D) (aD : M.mem A D)
    (fD : M.mem f D) (ff : Fn0_d κ D f) (aκ : M.MemberSubset A κ)
    (bounded : ∀ x, M.mem x A → ∀ y, Rd_entry_d x y f → M.mem y κ) :
    ∃ r, M.mem r D ∧ Fn0_d A κ r ∧ ∀ x y, Rd_entry_d x y r ↔ M.mem x A ∧ Rd_entry_d x y f := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let e : L.Domain → M.Domain := Subtype.val
  let a : L.Domain := ⟨A,aD⟩
  let k : L.Domain := ⟨κ,κD⟩
  let g : L.Domain := ⟨f,fD⟩
  have mem := smem_member_l I src.1 src.2
  have entry := image_entry_iff_l e (fun _ _ h => Subtype.ext h) (smem_full_l I src tr) (KP.exists_pair kD) Z.1
  let δ : Delta0BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  let ρ : Env L 1 := ⟨fun _ => g,fun _ => a⟩
  have read x y : (S1_binary.of_delta0 δ).schema.denote ρ x y ↔ Rd_entry_d x.val y.val f := by
    apply (S1_binary.of_delta0_sat_l δ ρ x y).trans
    apply (BinarySchema.read_open _ _ ρ x y).trans
    exact (rd_entry0_sat_l kD.1 ..).trans (entry x y g)
  obtain_dep ⟨r,rf,rows⟩ := s1_function_l kD (.of_delta0 δ) ρ a k (fun x hx => by
    obtain_dep ⟨y,yD,xy⟩ := ff.2.1 x.val (aκ x.val ((mem x a).mp hx))
    exact ⟨⟨y,yD⟩,(read x ⟨y,yD⟩).mpr xy⟩)
    (fun x _ y v xy xv => Subtype.ext ((fn0_function_l kp ff).1.2 x.val y.val v.val ((read x y).mp xy) ((read x v).mp xv)))
    (fun x hx y xy => (mem y k).mpr (bounded x.val ((mem x a).mp hx) y.val ((read x y).mp xy)))
  let η : Env L 3 := ⟨fun i => [a,k,r].get i,fun _ => a⟩
  have fn : Fn0_d A κ r.val := (fn0_sat_l Z.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I src tr (fn0_delta_l ..) η).mp ((fn0_sat_l kD.1 η ..).mpr rf))
  refine ⟨r.val,r.property,fn,fun x y => ⟨?_,?_⟩⟩
  · intro xy
    have b := fn.bound_l xy
    let u : L.Domain := ⟨x,tr A aD x b.1⟩
    let v : L.Domain := ⟨y,tr κ κD y b.2⟩
    exact ⟨b.1,(read u v).mp ((rows u v).mp ((entry u v r).mpr xy)).2⟩
  · rintro ⟨xA,xy⟩
    let u : L.Domain := ⟨x,tr A aD x xA⟩
    let v : L.Domain := ⟨y,(ff.bound_l xy).2⟩
    exact (entry u v r).mp ((rows u v).mpr ⟨(mem u a).mpr xA,(read u v).mpr xy⟩)

structure Co_id_class_d (κ P U j S d : M.Domain) : Prop where
  below : ∀ x, Rd_entry_d x d S ↔ ∃ a, M.mem a κ ∧ Rd_entry_d a x j
  above : ∀ a, Rd_entry_d κ a j → Rd_entry_d d a S
  reads : ∀ A a, M.mem A P → Rd_entry_d A a j → (Rd_entry_d d a S ↔ M.mem A U)

/-- 原坐标图本身是恒等函数的代表。它的前驱和正集读取与坐标重标号无关。 -/
theorem co_ult_id_class_l {ω κ D c R P H J E t A U o F π B S j : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP) (κD : M.mem κ D)
    (th : Sc_theory_d I ω D R) (lim : M.IsLimitOrdinal κ) (pow : FilterZF.Source_d D κ P)
    (ultra : FilterZF.Rel_ultra_d (ℳ := M) κ P H) (normal : Co_normal_d D κ H)
    (null : ∀ A, M.mem A H → ¬ M.mem A J) (bound : Id_bounded_d κ J)
    (ult : Il_rel_ultra_d I ω c D R κ H E t A U o F π B S j) :
    ∃ d, Rd_entry_d t d π ∧ Co_id_class_d κ P H j S d := by
  obtain_dep ⟨ft,bd,onto,_,hu,trace,family,model,map,rows⟩ := ult
  have tF := rc_coordinate_l Z hw src.1 (rf_ext_mem_l I Z.1 tr src) th ⟨κ,κD⟩ ft bd family
  obtain_dep ⟨d,_,td⟩ := model.map.projection.2.2 t tF
  have tf := fn0_function_l kp ft
  have coord {s i} (si : Rd_entry_d s i t) : M.mem i κ :=
    ((src.2 i κ).mp (bd s i si)).2.2
  have lifts {i} (iκ : M.mem i κ) : ∃ s, Rd_entry_d s i t :=
    onto i ((src.2 i κ).mpr ⟨tr κ κD i iκ,κD,iκ⟩)
  have point {C V} (cD : M.mem C D) (h : Rt_trace_d I E t R C V) :
      ∀ s i, Rd_entry_d s i t → (M.mem s V ↔ M.mem i C) := fun s i si =>
    (h.value_l I tf si).trans ⟨fun h => ((src.2 i C).mp h).2.2,
      fun h => (src.2 i C).mpr ⟨(ft.bound_l si).2,cD,h⟩⟩
  have pull {V} (vu : M.mem V U) :
      ∃ C, M.mem C H ∧ ∀ s i, Rd_entry_d s i t → (M.mem s V ↔ M.mem i C) := by
    obtain_dep ⟨C,ch,h⟩ := (trace V).mp vu
    exact ⟨C,ch,point ((pow C).mp (ultra.admissible C ch)).1 h⟩
  have preimage {C} (ch : M.mem C H) :
      ∃ V, M.mem V U ∧ ∀ s i, Rd_entry_d s i t → (M.mem s V ↔ M.mem i C) := by
    obtain_dep ⟨V,h⟩ := rt_trace_exists_l I Z E t R C
    exact ⟨V,(trace V).mpr ⟨C,ch,h⟩,point ((pow C).mp (ultra.admissible C ch)).1 h⟩
  have constant {x y} (xy : Rd_entry_d x y j) := ((rows x y).mp xy).2
  have tail a (aκ : M.mem a κ) : ∃ C, M.mem C H ∧ ∀ i, M.mem i C → M.mem a i := by
    obtain_dep ⟨b,bκ,ab⟩ := lim.2.2 a aκ
    have bp := (pow b).mpr ⟨tr κ κD b bκ,lim.1.transitive b bκ⟩
    obtain_dep ⟨C,cP,hC⟩ := ultra.field.diff b bp
    refine ⟨C,(ultra.complement_l bp cP hC).mpr (fun bh => null b bh (bound b bκ)),?_⟩
    intro i iC
    obtain ⟨iκ,ib⟩ := (hC i).mp iC
    rcases lim.1.wellOrder.linear.compare b bκ i iκ with eq | bi | bi
    · exact (Z.1.eq_of_same_members _ _ eq) ▸ ab
    · exact (lim.1.mem iκ).transitive b bi a ab
    · exact (ib bi).elim
  refine ⟨d,td,⟨fun x => ⟨?_,?_⟩,?_,fun C y cP cy => ⟨?_,?_⟩⟩⟩
  · intro xd
    obtain_dep ⟨g,gx⟩ := (model.map.range x).mp (model.code.2.2.2 x d xd).1
    obtain_dep ⟨gg,f,rf,eval⟩ := (family g).mp (model.map.projection.input_mem_of_pairMember gx)
    obtain_dep ⟨fD,Q,qD,ff⟩ := (rf_fun_mem_l I Z.1 tr src κD).mp rf
    have val s i y (si : Rd_entry_d s i t) : Rd_entry_d s y g ↔ Rd_entry_d i y f :=
      (eval s i y si).trans (rf_val_mem_l I Z.1 tr src fD)
    obtain_dep ⟨V,vu,read⟩ := (model.relation g t x d gx td).mp xd
    obtain_dep ⟨C,ch,cut⟩ := pull vu
    obtain ⟨cD,cκ⟩ := (pow C).mp (ultra.admissible C ch)
    have reg i (iC : M.mem i C) y (iy : Rd_entry_d i y f) : M.mem y i := by
      obtain_dep ⟨s,si⟩ := lifts (cκ i iC)
      obtain_dep ⟨v,_,w,_,sv,sw,vw⟩ := read s ((cut s i si).mpr iC)
      have v_y := (fn0_function_l kp gg).1.2 s v y sv ((val s i y si).mpr iy)
      have w_i := tf.1.2 s w i sw si
      exact v_y ▸ w_i ▸ ((src.2 v w).mp vw).2.2
    obtain_dep ⟨r,rD,rr,restrict⟩ := co_restrict_inside_l Z tr src kD κD cD fD
      (ff.mono_target_l (tr Q qD)) cκ
      (fun i iC y iy => lim.1.transitive i (cκ i iC) y (reg i iC y iy))
    obtain_dep ⟨a,L,aκ,lh,_,lr⟩ := normal C r ch rD rr
      (fun i y _ iy => reg i ((restrict i y).mp iy).1 y ((restrict i y).mp iy).2)
    obtain_dep ⟨W,wu,cutW⟩ := preimage lh
    obtain_dep ⟨y,_,ay⟩ := map.1.1.2.2 a (tr κ κD a aκ)
    obtain_dep ⟨h,_,hc,hy⟩ := constant ay
    have eq : x = y := (rp_kernel_l I Z.1 hu.base model.map gx hy).mpr ⟨W,wu,fun s sw => by
      have sE := hu.base.bounds W wu s sw
      obtain_dep ⟨i,_,si⟩ := tf.2.2 s sE
      have iL := (cutW s i si).mp sw
      exact ⟨a,tr κ κD a aκ,(val s i a si).mpr ((restrict i a).mp (lr i iL)).2,hc s sE⟩⟩
    exact ⟨a,aκ,eq.symm ▸ ay⟩
  · rintro ⟨a,aκ,ax⟩
    obtain_dep ⟨g,_,gc,gx⟩ := constant ax
    obtain_dep ⟨C,ch,read⟩ := tail a aκ
    obtain_dep ⟨V,vu,cut⟩ := preimage ch
    exact (model.relation g t x d gx td).mpr ⟨V,vu,fun s sv => by
      have sE := hu.base.bounds V vu s sv
      obtain_dep ⟨i,iD,si⟩ := tf.2.2 s sE
      have aD := tr κ κD a aκ
      exact ⟨a,aD,i,iD,gc s sE,si,(src.2 a i).mpr ⟨aD,iD,read i ((cut s i si).mp sv)⟩⟩⟩
  · intro y ky
    obtain_dep ⟨g,_,gc,gy⟩ := constant ky
    exact (model.relation t g d y td gy).mpr ⟨E,hu.base.top,fun s sE => by
      obtain_dep ⟨i,iD,si⟩ := tf.2.2 s sE
      exact ⟨i,iD,κ,κD,si,gc s sE,(src.2 i κ).mpr ⟨iD,κD,coord si⟩⟩⟩
  · intro dy
    obtain_dep ⟨g,gF,gc,gy⟩ := constant cy
    have gg := ((family g).mp gF).1
    obtain_dep ⟨V,vu,read⟩ := (model.relation t g d y td gy).mp dy
    obtain_dep ⟨L,lh,cut⟩ := pull vu
    exact ultra.upward L C lh cP (fun i iL => by
      obtain_dep ⟨s,si⟩ := lifts (ultra.base.bounds L lh i iL)
      have sV := (cut s i si).mpr iL
      obtain_dep ⟨v,_,w,_,sv,sw,vw⟩ := read s sV
      have v_i := tf.1.2 s v i sv si
      have w_C := (fn0_function_l kp gg).1.2 s w C sw (gc s (tf.input_mem_of_pairMember si))
      exact v_i ▸ w_C ▸ ((src.2 v w).mp vw).2.2)
  · intro ch
    obtain_dep ⟨g,_,gc,gy⟩ := constant cy
    obtain_dep ⟨V,vu,cut⟩ := preimage ch
    exact (model.relation t g d y td gy).mpr ⟨V,vu,fun s sv => by
      have sE := hu.base.bounds V vu s sv
      obtain_dep ⟨i,iD,si⟩ := tf.2.2 s sE
      have cD := ((pow C).mp cP).1
      exact ⟨i,iD,C,cD,si,gc s sE,(src.2 i C).mpr ⟨iD,cD,(cut s i si).mp sv⟩⟩⟩

end YesMetaZFC.SetTheory.Pmax
