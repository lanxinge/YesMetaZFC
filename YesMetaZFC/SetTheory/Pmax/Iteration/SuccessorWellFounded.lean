import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalCover
import YesMetaZFC.SetTheory.Pmax.Iteration.OrdinalWindow
import YesMetaZFC.SetTheory.Ideal.WeakRank
import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! # 实际后继商的外部良基性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 常值像以下的整个原商窗口由同一个源内函数集合覆盖。
    商关系在每个有界代表上读作同一个原理想泛型的点态关系。 -/
theorem Il_rel_ultra_d.window_wf_l {ω H E t A U c X R κ J q a F p B T j β : M.Domain}
    (src : Smdl_d I c X R) (k : M.mem κ X) (hj : M.mem J X)
    (h : Il_rel_ultra_d I ω c X R κ H E t A U a F p B T j)
    (g : Il_pos_generic_d X R κ J q H) (hw : M.IsOmega ω)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.2.1))
    (power : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ P,
      (smdl_structure_l I (R := R) src.2.1).IsPowerSetOf P A)
    (enum : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ ν L,
      (smdl_structure_l I (R := R) src.2.1).IsOrdinal ν ∧
      (smdl_structure_l I (R := R) src.2.1).IsSetFunctionFromTo (kp_pair_l kp) L ν A ∧
      (smdl_structure_l I (R := R) src.2.1).IsSetSurjectiveOnto (kp_pair_l kp) L ν A)
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.2.1).mem)
    {w η : (smdl_structure_l I (R := R) src.2.1).Domain}
    (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega w)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,k⟩ ⟨J,hj⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) w ⟨κ,k⟩ ⟨J,hj⟩)
    (ηβ : Rd_entry_d η.val β j) :
    _root_.WellFounded (fun (x y : {v // Rd_entry_d v β T}) => Rd_entry_d x.val y.val T) := by
  let N := smdl_structure_l I (R := R) src.2.1
  let d : N.Domain := ⟨κ,k⟩
  let Q : N.Domain := ⟨q,g.1⟩
  let H₀ (b : N.Domain) := M.mem b.val H
  obtain_dep ⟨L,order,O,_⟩ := id_quotient_order_l kp Q
  obtain_dep ⟨hX,pos,gen⟩ := (il_pos_generic_iff_l Z src d ⟨J,hj⟩ Q L order).mp g
  obtain_dep ⟨b,bH⟩ := gen.inhabited
  obtain_dep ⟨ft,dom,onto,srcsets,ultra,trace,family,model,_,rows⟩ := h
  have rep := (rc_family_native_l I src.2.1 kp.1 d ft).mp family
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kp.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp d η
  obtain_dep ⟨V,hV⟩ := power P
  obtain_dep ⟨C,hC⟩ := rp_family_exists_l kp d η V
  have spec f : N.mem f C ↔ Fn0_d d η f := by
    refine (hC f).trans ⟨And.right,fun h => ⟨(hV f).mpr ?_,h⟩⟩
    exact fun t ht => (hP t).mpr (h.1 t ht)
  let φ : Delta0BinarySchema 0 := {code := .mem 1 0,delta0 := Formula.IsDelta0.mem ..}
  obtain_dep ⟨S,hS⟩ := rw_rel_exists_l kp φ ⟨Fin.elim0,fun _ => η⟩ η
  have well : Wf_rel_d η S := by
    classical
    intro Y _ hY
    have minimal (x : N.Domain) (hx : N.mem x Y) :
        ∃ a, N.mem a Y ∧ ∀ z, N.mem z Y → ¬ N.mem z a := by
      induction x using wf.induction with
      | h x ih =>
        by_cases h : ∃ z, N.mem z Y ∧ N.mem z x
        · obtain_dep ⟨z,hz,zx⟩ := h
          exact ih z zx hz
        · exact ⟨x,hx,fun z hz zx => h ⟨z,hz,zx⟩⟩
    obtain_dep ⟨x,hx⟩ := hY
    obtain_dep ⟨a,ha,m⟩ := minimal x hx
    exact ⟨a,ha,fun z hz za => m z hz ((hS.entry_l kp).mp za).2.2⟩
  have rank := id_weak_precipitous_rel_wf_l kp sep power enum wf wω ideal prec O pos order gen bH well
    (fun f => (spec f).mp)
  let r (f e : {f // N.mem f C}) := ∃ b, H₀ b ∧ ∀ x, N.mem x b → ∃ y z,
    Rd_entry_d x y e.val ∧ Rd_entry_d x z f.val ∧ Rd_entry_d z y S
  have r_wf : _root_.WellFounded r := rank
  let W := {y // Rd_entry_d y β T}
  let v (x y : W) := Rd_entry_d x.val y.val T
  let link (f : {f // N.mem f C}) (y : W) :=
    ∃ g, Rd_entry_d g y.val p ∧ Rc_graph_d I X R t f.val.val g
  have cover (y : W) : ∃ f, link f y := by
    obtain_dep ⟨g,_,gy,_,f,ff,code⟩ := rc_bounded_representative_l Z hw src ext th d ft dom
      ultra.base ultra.proper rep model ((rows η.val β).mp ηβ) y.property
    exact ⟨⟨f,(spec f).mpr ff⟩,g,gy,code⟩
  have descend (f e : {f // N.mem f C}) (y z : W) (fl : link f y) (el : link e z) (yz : v y z) : r f e := by
    obtain_dep ⟨g,gy,gcode⟩ := fl
    obtain_dep ⟨h,hz,hcode⟩ := el
    have gf := model.map.functions g (model.map.projection.input_mem_of_pairMember gy)
    have hf := model.map.functions h (model.map.projection.input_mem_of_pairMember hz)
    have evg := (rc_graph_native_l I src.2.1 kp.1 ft gf f.val).mp gcode
    have evh := (rc_graph_native_l I src.2.1 kp.1 ft hf e.val).mp hcode
    obtain_dep ⟨V,hV,point⟩ := (model.relation g h y.val z.val gy hz).mp yz
    obtain_dep ⟨b,bH,btrace⟩ := (trace V).mp hV
    let a : N.Domain := ⟨b,hX b bH⟩
    refine ⟨a,bH,fun x xa => ?_⟩
    have ax := (pos a).mp (gen.proper a bH).1
    obtain_dep ⟨s,sx⟩ := onto x.val (ax.1 x xa)
    have sV := (btrace.value_l I (fn0_function_l (ZF.modelsKP Z) ft) sx).mpr xa
    obtain_dep ⟨i,hi,j,hj,si,sj,ij⟩ := point s sV
    let u : N.Domain := ⟨i,hi⟩
    let v : N.Domain := ⟨j,hj⟩
    have xu := (evg s x u sx).mp si
    have xv := (evh s x v sx).mp sj
    exact ⟨v,u,xv,xu,(hS.entry_l kp).mpr
      ⟨(((spec f.val).mp f.property).bound_l xu).2,(((spec e.val).mp e.property).bound_l xv).2,ij⟩⟩
  have transfer (f : {f // N.mem f C}) (a : Acc r f) : ∀ y, link f y → Acc v y := by
    induction a with
    | intro f _ ih =>
      intro y fy
      refine .intro y fun z zy => ?_
      obtain_dep ⟨e,ez⟩ := cover z
      exact ih e (descend e f z y ez fy zy) z ez
  refine ⟨fun y => ?_⟩
  obtain_dep ⟨f,fy⟩ := cover y
  exact transfer f (r_wf.apply f) y fy

/-- 原后继指定的换码把每个常值窗口的外部良基性送到输入史的实际目标。 -/
theorem il_succ_window_wf_l {ω c X R κ J H a B T j : M.Domain}
    (src : Smdl_d I c X R) (dst : Smdl_d I a B T)
    (h : Il_succ_d I ω c X R κ J H a B T j) (hw : M.IsOmega ω)
    (k : M.mem κ X) (hj : M.mem J X) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (sep : Sep_schema_d (smdl_structure_l I (R := R) src.2.1))
    (power : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ P, (smdl_structure_l I (R := R) src.2.1).IsPowerSetOf P A)
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.2.1).mem) {w : (smdl_structure_l I (R := R) src.2.1).Domain} (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega w)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,k⟩ ⟨J,hj⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) w ⟨κ,k⟩ ⟨J,hj⟩)
    (en : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ ν L, (smdl_structure_l I (R := R) src.2.1).IsOrdinal ν ∧
      (smdl_structure_l I (R := R) src.2.1).IsSetFunctionFromTo (kp_pair_l kp) L ν A ∧ (smdl_structure_l I (R := R) src.2.1).IsSetSurjectiveOnto (kp_pair_l kp) L ν A)
    {η : (smdl_structure_l I (R := R) src.2.1).Domain} {β : M.Domain} (ηβ : Rd_entry_d η.val β j) :
    _root_.WellFounded (fun (x y : {v // Rd_entry_d v β T}) => Rd_entry_d x.val y.val T) := by
  obtain_dep ⟨q,E,t,A,U,b,F,p,C,S,g,ν,generic,raw,_,bij,rec,comp⟩ := h
  obtain_dep ⟨α,ηα,αβ⟩ := (comp.2 η.val β).mp ηβ
  have old := raw.window_wf_l Z src k hj generic hw kp th sep power en wf wω ideal prec ηα
  have m := raw.2.2.2.2.2.2.2.1.code
  let P := {v // Rd_entry_d v α S}
  let Q := {v // Rd_entry_d v β T}
  let r (x y : P) := Rd_entry_d x.val y.val S
  let s (x y : Q) := Rd_entry_d x.val y.val T
  have lift (y : Q) : ∃ x : P, Rd_entry_d x.val y.val ν := by
    obtain_dep ⟨x,hx,xy⟩ := bij.2 y.val (dst.2.2.2 y.val β y.property).1
    exact ⟨⟨x,(rec.relation_l I Z hw m dst xy αβ).mpr y.property⟩,xy⟩
  have acc (x : P) (hx : Acc r x) : ∀ y : Q, Rd_entry_d x.val y.val ν → Acc s y := by
    induction hx with
    | intro x _ ih =>
      intro y xy
      refine .intro y fun z zy => ?_
      obtain_dep ⟨u,uz⟩ := lift z
      exact ih u ((rec.relation_l I Z hw m dst uz xy).mpr zy) z uz
  refine ⟨fun y => ?_⟩
  obtain_dep ⟨x,xy⟩ := lift y
  exact acc x (old.apply x) y xy

/-- 若源行中每个对象有传递容器，则实际后继的整个成员关系外部良基。 -/
theorem il_succ_external_wf_l {ω c X R κ J H a B T j : M.Domain}
    (src : Smdl_d I c X R) (dst : Smdl_d I a B T)
    (h : Il_succ_d I ω c X R κ J H a B T j) (hw : M.IsOmega ω)
    (k : M.mem κ X) (hj : M.mem J X) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (sep : Sep_schema_d (smdl_structure_l I (R := R) src.2.1))
    (power : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ P, (smdl_structure_l I (R := R) src.2.1).IsPowerSetOf P A)
    (wf : _root_.WellFounded (smdl_structure_l I (R := R) src.2.1).mem) {w : (smdl_structure_l I (R := R) src.2.1).Domain} (wω : (smdl_structure_l I (R := R) src.2.1).IsOmega w)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.2.1) ⟨κ,k⟩ ⟨J,hj⟩)
    (prec : Id_precipitous_d (M := smdl_structure_l I (R := R) src.2.1) w ⟨κ,k⟩ ⟨J,hj⟩)
    (en : ∀ A : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ ν L, (smdl_structure_l I (R := R) src.2.1).IsOrdinal ν ∧
      (smdl_structure_l I (R := R) src.2.1).IsSetFunctionFromTo (kp_pair_l kp) L ν A ∧ (smdl_structure_l I (R := R) src.2.1).IsSetSurjectiveOnto (kp_pair_l kp) L ν A)
    (trans : ∀ x : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ A, (smdl_structure_l I (R := R) src.2.1).mem x A ∧ (smdl_structure_l I (R := R) src.2.1).TransitiveSet A) :
    _root_.WellFounded (smdl_structure_l I (R := T) dst.2.1).mem := by
  let L₀ := smdl_structure_l I (R := R) src.2.1
  let K₀ := smdl_structure_l I (R := T) dst.2.1
  have map := (h.arrow_l Z).2
  have acc {b : (K₀).Domain} (tr : (K₀).TransitiveSet b)
      (well : _root_.WellFounded (fun (x y : {v // Rd_entry_d v b.val T}) => Rd_entry_d x.val y.val T)) :
      ∀ x : (K₀).Domain, (K₀).mem x b → Acc (K₀).mem x := by
    let F (x : {v // Rd_entry_d v b.val T}) : (K₀).Domain := ⟨x.val,(dst.2.2.2 x.val b.val x.property).1⟩
    have desc (x : {v // Rd_entry_d v b.val T}) : Acc (K₀).mem (F x) := by
      induction x using well.induction with
      | h x ih =>
        refine .intro (F x) fun y hy => ?_
        let y' : {v // Rd_entry_d v b.val T} := ⟨y.val,tr (F x) x.property y hy⟩
        have eq : F y' = y := Subtype.ext rfl
        exact eq ▸ ih y' hy
    exact fun x hx => desc ⟨x.val,hx⟩
  refine ⟨fun x => ?_⟩
  obtain_dep ⟨a,a',aa,xa⟩ := h.constant_container_l Z hw src dst k kp x.property
  let y : (L₀).Domain := ⟨a,map.1.1.input_mem_of_pairMember aa⟩
  obtain_dep ⟨B,yB,tr⟩ := trans y
  obtain_dep ⟨b,hb,Bb⟩ := map.1.1.2.2 B.val B.property
  let v : (K₀).Domain := ⟨b,hb⟩
  let ρ : Env L₀ 1 := ⟨fun _ => B,fun _ => B⟩
  let σ : Env K₀ 1 := ⟨fun _ => v,fun _ => v⟩
  have tr' : (K₀).TransitiveSet v := (Formula.satisfies_isTransitive_iff σ .newest).mp
    ((smap_source_l I Z hw src dst map (Formula.isTransitive (.newest : Term 1))
      (Formula.isTransitive_freeClosed .newest rfl) ρ σ (fun _ => Bb)).mp
      ((Formula.satisfies_isTransitive_iff ρ .newest).mpr tr))
  have a'b := (map.relation_l I Z hw src dst aa Bb).mp yB
  exact acc tr' (il_succ_window_wf_l Z src dst h hw k hj kp th sep power wf wω ideal prec en Bb)
    x (tr' ⟨a',map.1.1.output_mem_of_pairMember aa⟩ a'b x xa)

end YesMetaZFC.SetTheory.Pmax
