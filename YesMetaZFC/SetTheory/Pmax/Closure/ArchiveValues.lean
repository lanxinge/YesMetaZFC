import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveScope

/-! # 沿同一实际坍塌读取早期模型与过渡图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 读取一组已经落在实际坍塌域中的参数。所有闭自由变量的有界公式共用这一组值。 -/
theorem cl_collapse_values_l {W R D Y e : M.Domain} (ne : ∃ x, M.mem x W)
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e) {n : Nat}
    (v : Fin (n+1) → (smdl_structure_l I (R := R) ne).Domain) (owned : ∀ i, M.mem (v i).val D) :
    ∃ a : Fin (n+1) → M.Domain, (∀ i, Rd_entry_d (v i).val (a i) e) ∧
      ∀ φ : Formula 1 (n+1), φ.FreeClosed → φ.IsDelta0 →
        (Formula.satisfies (⟨v,fun _ => v 0⟩ : Env (smdl_structure_l I (R := R) ne) (n+1)) φ ↔
        Formula.satisfies (⟨a,fun _ => a 0⟩ : Env M (n+1)) φ) := by
  obtain_dep ⟨a,edges⟩ := Classical.axiomOfChoice (fun i => iso.function.2.1 (v i).val (owned i))
  refine ⟨a,fun i => (edges i).2,fun φ cl δ => ?_⟩
  exact cl_initial_collapse_delta_l Z ne ⟨(v 0).val,owned 0⟩ init iso φ cl δ
    ⟨v,fun _ => v 0⟩ ⟨a,fun _ => a 0⟩ (fun i => (edges i).2)

/-- 一个已解码的载体包含原始载体全部成员的坍塌值。 -/
theorem cl_collapse_members_l {W R D Y e : M.Domain} (ne : ∃ x, M.mem x W)
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e)
    {A : (smdl_structure_l I (R := R) ne).Domain} {a : M.Domain} (ha : Rd_entry_d A.val a e) :
    ∀ x, M.mem x a ↔ ∃ b : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem b A ∧ Rd_entry_d b.val x e := by
  intro x
  refine ((iso.graph_l.2 A.val a ha).2.2 x).trans ⟨?_,?_⟩
  · rintro ⟨b,bd,ba,bx⟩
    exact ⟨⟨b,init.1 b bd⟩,ba,bx⟩
  · rintro ⟨b,ba,bx⟩
    exact ⟨b.val,(iso.function.bound_l bx).1,ba,bx⟩

/-- 对同一个成员截面的旧坍塌，保留其全部旧值，并把指定该截面的对象解为旧传递像。 -/
theorem cl_collapse_section_l {W R D Y e D₀ A f : M.Domain} (ne : ∃ x, M.mem x W)
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e)
    (initial : Cl_initial_d D₀ W R) (old : Wc_iso_d D₀ R A f)
    (a : (smdl_structure_l I (R := R) ne).Domain) (ad : M.mem a.val D)
    (carrier : ∀ x, M.mem x D₀ ↔ M.mem x W ∧ Rd_entry_d x a.val R) :
    Rd_entry_d a.val A e ∧ ∀ x y, Rd_entry_d x y f → Rd_entry_d x y e := by
  have sub : M.MemberSubset D₀ D := fun x hx =>
    init.2 a.val ad x ((carrier x).mp hx).1 ((carrier x).mp hx).2
  have keep x y (xy : Rd_entry_d x y f) : Rd_entry_d x y e := by
    obtain_dep ⟨u,_,xu⟩ := iso.function.2.1 x (sub x (old.function.bound_l xy).1)
    have eq := cl_initial_rank_l K (ZF.separates_l Z) sub (fun b hb c hc cb =>
      initial.2 b hb c (init.1 c hc) cb) (fun _ _ _ _ => Iff.rfl) old iso xy xu
    exact eq.symm ▸ xu
  obtain_dep ⟨a',_,aa⟩ := iso.function.2.1 a.val ad
  have eq : a' = A := Z.1.eq_of_same_members a' A (fun y => by
    refine (cl_collapse_members_l Z ne init iso aa y).trans ⟨?_,?_⟩
    · rintro ⟨x,xa,xy⟩
      obtain_dep ⟨v,vA,xv⟩ := old.function.2.1 x.val ((carrier x.val).mpr ⟨x.property,xa⟩)
      exact (fn0_function_l K iso.function).1.2 x.val v y (keep x.val v xv) xy ▸ vA
    · intro yA
      obtain_dep ⟨x,xd,xy⟩ := old.onto y yA
      obtain_dep ⟨xW,xa⟩ := (carrier x).mp xd
      exact ⟨⟨x,xW⟩,xa,keep x y xy⟩)
  exact ⟨eq ▸ aa,keep⟩

/-- 原图上的有序对求值和同一坍塌中的实际求值完全对应。 -/
theorem cl_collapse_entry_l {W R D Y e : M.Domain} (ne : ∃ x, M.mem x W)
    (ext : Extensional (smdl_structure_l I (R := R) ne))
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e)
    {x y f : (smdl_structure_l I (R := R) ne).Domain} {a b g : M.Domain}
    (xa : Rd_entry_d x.val a e) (yb : Rd_entry_d y.val b e) (fg : Rd_entry_d f.val g e) :
    Rd_entry_d x y f ↔ Rd_entry_d a b g := by
  let S := smdl_structure_l I (R := R) ne
  let ρ : Env S 3 := ⟨fun i => [x,y,f].get i,fun _ => x⟩
  let η : Env M 3 := ⟨fun i => [a,b,g].get i,fun _ => a⟩
  let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  exact (rd_entry0_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((cl_initial_collapse_delta_l Z ne ⟨x.val,(iso.function.bound_l xa).1⟩ init iso φ
      (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..) ρ η
      (Fin.cases xa (Fin.cases yb (Fin.cases fg (fun i => i.elim0))))).trans
      (rd_entry0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)))

/-- 严格前段的阶段序数与先前共同临界初段的精确序型一致。 -/
theorem Cl_prefix_scope_d.length_read_l {W R B D Y e β f : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP)
    (cert : Co_strength_check0_d w) (lim : (smdl_structure_l I (R := R) ne).IsLimitOrdinal (w 10))
    (initial : Cl_initial_d B W R) (old : Wc_iso_d B R β f)
    (below : ∀ x, M.mem x B ↔ M.mem x W ∧ Rd_entry_d x (w 10).val R) :
    ∃ α, Rd_entry_d (w 10).val β e ∧ Rd_entry_d (w 1).val α e ∧
      M.IsLimitOrdinal β ∧ M.SuccessorOf α β ∧
      ∀ i, M.mem i β ↔ ∃ t : (smdl_structure_l I (R := R) ne).Domain,
        (smdl_structure_l I (R := R) ne).mem t (w 10) ∧ Rd_entry_d t.val i e := by
  let N := smdl_structure_l I (R := R) ne
  obtain_dep ⟨be,_⟩ := cl_collapse_section_l Z ne scope.initial scope.iso initial old (w 10) scope.height_mem below
  obtain_dep ⟨α,_,ae⟩ := scope.iso.function.2.1 _ scope.length_mem
  let ρ : Env N 2 := ⟨Fin.cases (w 10) (fun _ => w 1),fun _ => w 10⟩
  let η : Env M 2 := ⟨Fin.cases β (fun _ => α),fun _ => β⟩
  let φ : Formula 1 2 := KP.limit0_m (.bound 0)
  let ψ : Formula 1 2 := KP.succ0_m (.bound 1) (.bound 0)
  have move (χ : Formula 1 2) (cl : χ.FreeClosed) (δ : χ.IsDelta0) :=
    cl_initial_collapse_delta_l Z ne ⟨(w 10).val,scope.height_mem⟩ scope.initial scope.iso χ cl δ ρ η
      (Fin.cases be (fun _ => ae))
  have bLim := (KP.limit0_sat_l K η (.bound 0)).mp
    ((move φ (KP.limit0_m_freeClosed _ rfl) (KP.limit0_delta_l ..)).mp ((KP.limit0_sat_l kp ρ (.bound 0)).mpr lim))
  have succ := (KP.succ0_sat_l K.1 η (.bound 1) (.bound 0)).mp
    ((move ψ (KP.succ0_m_freeClosed _ _ rfl rfl) (KP.succ0_delta_l ..)).mp
      ((KP.succ0_sat_l kp.1 ρ (.bound 1) (.bound 0)).mpr cert.2.1))
  exact_pack ⟨α,be,ae,bLim,succ,cl_collapse_members_l Z ne scope.initial scope.iso be⟩

/-- 严格早期的模型码解出实际传递成员模型，且完整保留原载体截面。 -/
theorem Cl_prefix_scope_d.chart_read_l {W R B D Y e : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D Y e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP)
    {i c X S : (smdl_structure_l I (R := R) ne).Domain}
    (hi : (smdl_structure_l I (R := R) ne).mem i (w 10)) (ic : Rd_entry_d i c (w 3))
    (chart : Co_member0_d c X S) :
    ∃ d A T, Rd_entry_d c.val d e ∧ Rd_entry_d X.val A e ∧ Rd_entry_d S.val T e ∧
      M.TransitiveSet A ∧ Smem_d I d A T ∧
      ∀ x, M.mem x A ↔ ∃ a : (smdl_structure_l I (R := R) ne).Domain,
        (smdl_structure_l I (R := R) ne).mem a X ∧ Rd_entry_d a.val x e := by
  let N := smdl_structure_l I (R := R) ne
  obtain_dep ⟨cd,xd,sd⟩ := scope.chart i c X S hi ic chart
  let v : Fin 3 → N.Domain := fun i => [c,X,S].get i
  obtain_dep ⟨a,edges,move⟩ := cl_collapse_values_l Z ne scope.initial scope.iso v
    (Fin.cases cd (Fin.cases xd (Fin.cases sd (fun i => i.elim0))))
  let φ := co_member0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have src := (co_member0_sat_l kp.1 (⟨v,fun _ => v 0⟩ : Env N 3) (.bound 0) (.bound 1) (.bound 2)).mpr chart
  have dst := (co_member0_sat_l Z.1 (⟨a,fun _ => a 0⟩ : Env M 3) (.bound 0) (.bound 1) (.bound 2)).mp
    ((move φ (co_member0_m_freeClosed _ _ _ rfl rfl rfl) (co_member0_delta_l ..)).mp src)
  obtain_dep ⟨tr,sm⟩ := (co_member0_iff_l K).mp dst
  exact_pack ⟨a 0,a 1,a 2,edges 0,edges 1,edges 2,tr,sm,cl_collapse_members_l Z ne scope.initial scope.iso (edges 1)⟩

/-- 从原档案解码任意两个严格早期行之间的实际函数，并保留全部逐点对应。 -/
theorem Cl_prefix_scope_d.arrow_read_l {W R B D V e A C : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    {i j c X S d Y T f : (smdl_structure_l I (R := R) ne).Domain}
    (hi : (smdl_structure_l I (R := R) ne).mem i (w 10))
    (hj : (smdl_structure_l I (R := R) ne).mem j (w 10))
    (ic : Rd_entry_d i c (w 3)) (src : Co_member0_d c X S)
    (jd : Rd_entry_d j d (w 3)) (dst : Co_member0_d d Y T)
    (leg : It_map0_d (w 4) i j f) (xa : Rd_entry_d X.val A e) (yc : Rd_entry_d Y.val C e) :
    ∃ g, Rd_entry_d f.val g e ∧ M.IsSetFunctionFromTo I g A C ∧
      ∀ x y : (smdl_structure_l I (R := R) ne).Domain, ∀ a b,
        Rd_entry_d x.val a e → Rd_entry_d y.val b e → (Rd_entry_d x y f ↔ Rd_entry_d a b g) := by
  let N := smdl_structure_l I (R := R) ne
  have fd := scope.arrow i j c X S d Y T f hi hj ic src jd dst leg
  obtain_dep ⟨g,_,fg⟩ := scope.iso.function.2.1 f.val fd
  let ρ : Env N 3 := ⟨fun i => [X,Y,f].get i,fun _ => X⟩
  let η : Env M 3 := ⟨fun i => [A,C,g].get i,fun _ => A⟩
  let φ := fn0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have read := cl_initial_collapse_delta_l Z ne ⟨f.val,fd⟩ scope.initial scope.iso φ
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (fn0_delta_l ..) ρ η
    (Fin.cases xa (Fin.cases yc (Fin.cases fg (fun i => i.elim0))))
  have fs := (cl_archive_arrow_l kp cert.1 ic src jd dst leg).1
  have fn := fn0_function_l K ((fn0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    (read.mp ((fn0_sat_l kp.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr fs)))
  exact ⟨g,fg,fn,fun _ _ _ _ x y => cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso x y fg⟩

/-- 原档案的恒等腿在解码后是具有全内部初等性的实际恒等图。 -/
theorem Cl_prefix_scope_d.identity_read_l {ω W R B D V e A g b : M.Domain} {ne : ∃ x, M.mem x W}
    {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (hw : M.IsOmega ω) (cert : Co_strength_check0_d w)
    {i c X S f : (smdl_structure_l I (R := R) ne).Domain}
    (hi : (smdl_structure_l I (R := R) ne).mem i (w 10))
    (ic : Rd_entry_d i c (w 3)) (src : Co_member0_d c X S) (leg : It_map0_d (w 4) i i f)
    (xa : Rd_entry_d X.val A e) (fg : Rd_entry_d f.val g e) :
    Smap_d I ω b b A A g ∧ ∀ x y, Rd_entry_d x y g ↔ M.mem x A ∧ x = y := by
  obtain_dep ⟨h,fh,hf,read⟩ := scope.arrow_read_l Z kp cert hi hi ic src ic src leg xa xa
  have eq := (fn0_function_l K scope.iso.function).1.2 f.val h g fh fg
  subst h
  obtain_dep ⟨ia,_,_,_,sub⟩ := cl_archive_chart_l kp cert.1 ic src
  obtain_dep ⟨p,_,pf⟩ := it_map0_iff_l.mp leg
  have fb := (cert.1.1.2.2.1.bound_l pf).2
  have atoms := cert.1.1.2.2.2.2.1 i ia f fb leg
  have names := cl_collapse_members_l Z ne scope.initial scope.iso xa
  obtain_dep ⟨k,iden,row⟩ := smap_identity_l I Z (c := b) (X := A) hw
  have same : g = k := (fn0_of_function_l K hf).ext_l Z.1 (fn0_of_function_l K iden.1.1) (by
    intro x xA
    obtain_dep ⟨y,yA,xy⟩ := hf.2.2 x xA
    obtain_dep ⟨u,ux,ux'⟩ := (names x).mp xA
    obtain_dep ⟨v,vy,vy'⟩ := (names y).mp yA
    have uv := atoms u (sub u ux) v (sub v vy) ((read u v x y ux' vy').mpr xy)
    have e := (fn0_function_l K scope.iso.function).1.2 u.val x y ux' (uv.symm ▸ vy')
    exact ⟨y,xy,(row x y).mpr ⟨xA,e⟩⟩)
  exact same.symm ▸ ⟨iden,row⟩

end YesMetaZFC.SetTheory.Pmax
