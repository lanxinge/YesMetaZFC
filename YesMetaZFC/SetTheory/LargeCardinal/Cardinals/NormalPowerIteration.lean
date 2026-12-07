import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalPowerReflection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTransitive
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 后继正规有限幂与旧模型的实际正规超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_power_shift_d / nm_power_shift_m (n κ X D p j q r a b) in M using Z, Z.1 :=
  ⟪∃ f g A F, esp_entry(f,a,q) ∧ esp_entry(g,A,p) ∧ esp_entry(A,F,j) ∧ esp_entry(F,b,r) ∧
    ∀ s h, esp_entry(s,h,g) ↔ s ∈ D ∧ Nm_curry_value_d(n,κ,X,f,s,h)⟫

/-- 任意内部有限幂的实际约化幂良基且外延，原模型经常值图进入其传递坍塌。 -/
theorem nm_power_collapse_l (hZFC : M.Models ZFC)
    {ω κ U n D V X R c d G p C T : M.Domain} (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ)
    (wκ : M.mem ω κ) (measure : Nm_measure_d κ U) (hn : M.mem n ω)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (vp : Nm_power_d Z n D U V)
    (tx : M.TransitiveSet X) (src : Smem_d I c X R) (space : M.IsFunctionSpace I G D X)
    (model : Rp_model_d I D X V R d G p C T) :
    Wf_rel_d C T ∧ Wc_ext_d C T ∧
    ∃ Y j y K i, M.TransitiveSet Y ∧ Smem_d I y Y K ∧ Wc_graph_d C T j ∧
      M.IsSetBijectionFromTo I j C Y ∧ Smap_d I ω d y C Y j ∧ Smap_d I ω c d X C i ∧
      ∀ x B, Rd_entry_d x B i ↔ M.mem x X ∧ ∃ f, M.mem f G ∧ Rs_const_d D x f ∧ Rd_entry_d f B p := by
  have ultra := nm_power_ultra_l Z hw hκ wκ measure hn hd vp
  have complete := nm_power_cc_l Z hZFC hw hκ wκ measure hn hd vp
  obtain_dep ⟨_,wf,mem⟩ := wf_membership_l Z X
  have wx : Wf_rel_d X R := fun A sub hA => (wf A sub hA).imp fun a h =>
    ⟨h.1,fun x hx xa => h.2 x hx ((mem x a).mpr ((src.2 x a).mp xa))⟩
  have wf := rp_wf_l Z hw (ZFC.dc_l I hZFC hw) ultra.1 complete (fun _ h => h) wx model
  have ex : Wc_ext_d X R := by
    intro a ha b hb same
    exact Z.1.eq_of_same_members a b fun x => ⟨fun h => ((src.2 x b).mp ((same x (tx a ha x h)).mp
      ((src.2 x a).mpr ⟨tx a ha x h,ha,h⟩))).2.2,fun h => ((src.2 x a).mp ((same x (tx b hb x h)).mpr
      ((src.2 x b).mpr ⟨tx b hb x h,hb,h⟩))).2.2⟩
  obtain_dep ⟨i,ei,read⟩ := rp_full_diagonal_l hZFC hw ultra src.1 model space
  have ext := ei.extensional_l Z hw src.1 model.code ex
  obtain_dep ⟨Y,j,_,y,K,ty,graph,bj,dst,elem,_,_,_⟩ := wc_smaps_l Z hw model.code wf ext
  exact_pack ⟨wf,ext,Y,j,y,K,i,ty,dst,graph,bj,elem,ei,read⟩

/-- 沿同一末坐标的函数截面，实际后继有限幂与旧坍塌模型拥有的
正规超幂同构。旧模型的超幂只用其自身拥有的代表。 -/
theorem nm_power_iterate_l (hZFC : M.Models ZFC)
    {ω κ U n m D E V W S θ X R c d G p C T Y y K j u a v b
      G' q C' T' d' : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (measure : Nm_measure_d κ U)
    (hn : M.mem n ω) (hm : M.SuccessorOf m n) (space : Fseq_space_d I ω κ S)
    (hd : ∀ s, M.mem s D ↔ Fn0_d n κ s) (he : ∀ s, M.mem s E ↔ Fn0_d m κ s)
    (vp : Nm_power_d Z n D U V) (wp : Nm_power_d Z m E U W)
    (regular : M.IsRegularCardinal I θ) (rank : V_d I θ X) (src : Smem_d I c X R) (κX : M.mem κ X) (uX : M.mem U X)
    (functions : M.IsFunctionSpace I G D X) (old : Rp_model_d I D X V R d G p C T)
    (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    (collapse : Smap_d I ω d y C Y j) (bij : M.IsSetBijectionFromTo I j C Y)
    {k w : (smdl_structure_l I (R := K) dst.1.2.1).Domain}
    (κconst : Rs_const_d D κ u) (κp : Rd_entry_d u a p) (κj : Rd_entry_d a k.val j)
    (Uconst : Rs_const_d D U v) (Up : Rd_entry_d v b p) (Uj : Rd_entry_d b w.val j)
    (all : M.IsFunctionSpace I G' E X) (next : Rp_model_d I E X W R d' G' q C' T') :
    ∃ F e r N Q i t l Y₁ K₁ e₁ j₁ J₁ h h₁, Nm_measure_d k w ∧ (∀ f, M.mem f F ↔ M.mem f Y ∧ Fn0_d k.val Y f) ∧
      Rp_model_d I k.val Y w.val K e F r N Q ∧ M.IsSetBijectionFromTo I i C' N ∧ Smap_d I ω d' e C' N i ∧
      Wf_rel_d N Q ∧ M.TransitiveSet Y₁ ∧ Smem_d I e₁ Y₁ K₁ ∧ Wc_graph_d N Q j₁ ∧
      M.IsSetBijectionFromTo I j₁ N Y₁ ∧ Smap_d I ω e e₁ N Y₁ j₁ ∧
      Wc_graph_d C' T' J₁ ∧ M.IsSetBijectionFromTo I J₁ C' Y₁ ∧
      (∀ a b x, Rd_entry_d a b i → Rd_entry_d b x j₁ → Rd_entry_d a x J₁) ∧
      (∀ a b, Rd_entry_d a b i ↔ Nm_power_shift_d Z n κ X D p j q r a b) ∧
      Smap_d I ω d d' C C' l ∧
      Fn0_d E D t ∧
      (∀ s a z, M.mem s D → M.mem z E → Nm_append_d Z n s a z → Rd_entry_d z s t) ∧
      (∀ a b, Rd_entry_d a b l ↔ ∃ f g, Rd_entry_d f a p ∧ Cp0_d E D X t f g ∧ Rd_entry_d g b q) ∧
      Smap_d I ω y e Y N h ∧ Smap_d I ω y e₁ Y Y₁ h₁ ∧
      (∀ a b x y, Rd_entry_d a b l → Rd_entry_d a x j → Rd_entry_d b y i → Rd_entry_d x y h) ∧
      (∀ x y, Rd_entry_d x y h ↔ M.mem x Y ∧ ∃ f, M.mem f F ∧ Rs_const_d k.val x f ∧ Rd_entry_d f y r) ∧
      ∀ x z, Rd_entry_d x z h₁ ↔ M.mem x Y ∧ ∃ y, Rd_entry_d x y h ∧ Rd_entry_d y z j₁ := by
  let kp := ZF.modelsKP Z
  have tx := v_transitive_l I rank
  have on := hw.members_areOrdinals kp n hn
  obtain_dep ⟨m',hm',mω⟩ := hw.1.2 n hn
  have mω := hm'.eq Z.1 hm ▸ mω
  have oldU := nm_power_ultra_l Z hw hκ wκ measure hn hd vp
  have newU := nm_power_ultra_l Z hw hκ wκ measure mω he wp
  have internal : Nm_measure_d k w := by
    let φ : Formula 1 2 := nm_measure_m (.bound 1) .newest
    have cl : φ.FreeClosed := nm_measure_m_freeClosed _ _ rfl rfl
    let h : Nonempty {x // M.mem x X} := ⟨⟨κ,κX⟩⟩
    let ζ : Env (rt_model_l X h) 2 := ⟨Fin.cases ⟨U,uX⟩ (fun _ => ⟨κ,κX⟩),fun _ => ⟨κ,κX⟩⟩
    let ρ : Env (smdl_structure_l I (R := T) old.code.2.1) 2 :=
      ⟨Fin.cases ⟨b,old.map.projection.output_mem_of_pairMember Up⟩
        (fun _ => ⟨a,old.map.projection.output_mem_of_pairMember κp⟩),fun _ => ⟨a,old.map.projection.output_mem_of_pairMember κp⟩⟩
    let η : Env (smdl_structure_l I (R := K) dst.1.2.1) 2 := ⟨Fin.cases w (fun _ => k),fun _ => k⟩
    have ground := nm_measure_transitive_l Z.1 tx κX uX (fun _ => v_subset_mem_l I rank κX) measure
    have read : Formula.satisfies ζ φ := (nm_measure_sat_l (rt_model_ext_l Z.1 tx h) ζ _ _).mpr ground
    have truth := (rp_full_source_l hZFC hw oldU src.1 old functions φ cl (Fin.cases v (fun _ => u)) ρ
      (Fin.cases Up (fun _ => κp))).mpr ⟨D,oldU.1.2.1,fun s hs => ⟨⟨ζ.bound,ζ.free⟩,
        Fin.cases (Uconst s hs) (fun _ => κconst s hs),(smem_formula_l I src h φ ζ).mp read⟩⟩
    exact (nm_measure_sat_l (smem_ext_l I dst.1 dst.2 ty Z.1) η _ _).mp
      ((smap_source_l I Z hw old.code dst.1 collapse φ cl ρ η (Fin.cases Uj (fun _ => κj))).mp truth)
  have inner := nm_base_trans_l Z ty dst internal
  obtain_dep ⟨H,hs⟩ := ZF.exists_functionSpace Z I κ X
  obtain_dep ⟨_,id⟩ := ZF.exists_identityBijection Z I κ
  have κθ := ZF.v_ordinal_height_l Z rank hκ κX
  have own h (hH : M.mem h H) : M.mem h X :=
    (ZF.v_small_function_l Z regular κθ ⟨_,id.1⟩ κX rank ((hs h).mp hH)).choose_spec.2.2
  obtain_dep ⟨F,fam⟩ := rp_family_exists_l kp k.val Y Y
  have dom {g B h : M.Domain} (fg : M.IsSetFunctionFromTo I g D H)
      (gB : Rd_entry_d g B p) (Bh : Rd_entry_d B h j) : Fn0_d k.val Y h := by
    apply (nm_power_domain_l Z hZFC hw oldU tx src ty dst functions old collapse κX κconst κp gB κj Bh).mpr
    exact ⟨D,oldU.1.2.1,fun s sh => (fg.2.2 s sh).imp fun x hx => ⟨hx.2,fn0_of_function_l kp ((hs x).mp hx.1)⟩⟩
  obtain_dep ⟨h,fh,_⟩ := ZF.exists_constantFunction Z I (source := κ) κX
  obtain_dep ⟨g,fg,_⟩ := ZF.exists_constantFunction Z I (source := D) ((hs h).mpr fh)
  obtain_dep ⟨B,hB,gB⟩ := old.map.projection.2.2 g ((functions g).mpr (fg.mono_target_l I own))
  obtain_dep ⟨h,hY,Bh⟩ := collapse.1.1.2.2 B hB
  obtain_dep ⟨e,r,N,Q,nested⟩ := rp_model_exists_l I Z inner (fun f hf => ((fam f).mp hf).2) ⟨h,(fam h).mpr ⟨hY,dom fg gB Bh⟩⟩ K
  have trace {f g B : M.Domain} (gB : Rd_entry_d g B p)
      (read : ∀ s t, Rd_entry_d s t g ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s t) :
      M.IsSetFunctionFromTo I g D H := by
    have fn := fn0_function_l kp (old.map.functions g (old.map.projection.input_mem_of_pairMember gB))
    exact ⟨fn.1,fn.2.1,fun s sh => (fn.2.2 s sh).imp fun x hx =>
      ⟨(hs x).mpr (fn0_function_l kp ((read s x).mp hx.2).2.1),hx.2⟩⟩
  have compare (b₀ : Bool) {f g f' g' A B F₁ G₁ : M.Domain}
      (fA : Rd_entry_d f' A p) (gB : Rd_entry_d g' B p) (AF : Rd_entry_d A F₁ j) (BG : Rd_entry_d B G₁ j)
      (cf : ∀ s h, Rd_entry_d s h f' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X f s h)
      (cg : ∀ s h, Rd_entry_d s h g' ↔ M.mem s D ∧ Nm_curry_value_d Z n κ X g s h) :=
    nm_curry_reflect_l Z hZFC b₀ hw hκ wκ measure hn hm space hd he vp wp tx src ty dst functions old collapse
      (trace fA cf) (trace gB cg) own cf cg uX Uconst Up fA gB Uj AF BG
  have equal {a b x y : M.Domain} (ax : Nm_power_shift_d Z n κ X D p j q r a x)
      (by₀ : Nm_power_shift_d Z n κ X D p j q r b y) : a = b ↔ x = y := by
    obtain_dep ⟨f,f',A,u,fa,fA,Au,ux,cf⟩ := ax
    obtain_dep ⟨g,g',B,v,gb,gB,Bv,vy,cg⟩ := by₀
    exact (rp_kernel_l I Z.1 newU.1.base_l next.map fa gb).trans
      ((rp_atom_eq_l I (R := R)).symm.trans ((compare true fA gB Au Bv cf cg).trans
      ((rp_atom_eq_l I (R := K)).trans (rp_kernel_l I Z.1 inner nested.map ux vy).symm)))
  let ρ : Env M 8 := ⟨fun i => [n,κ,X,D,p,j,q,r].get i,fun _ => n⟩
  let φ : BinarySchema 8 := {
    code := closedₛ nm_power_shift_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest}
  have sat a b : φ.denote ρ a b ↔ Nm_power_shift_d Z n κ X D p j q r a b := readₛ nm_power_shift_sat_l Z ..
  obtain_dep ⟨i,fi,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := C') (target := N) (by
    intro a ha
    obtain_dep ⟨f,fa⟩ := (next.map.range a).mp ha
    obtain_dep ⟨g,fg,read⟩ := nm_curry_l Z on hm hd he (next.map.functions f (next.map.projection.input_mem_of_pairMember fa)) hs
    obtain_dep ⟨B,hB,gB⟩ := old.map.projection.2.2 g ((functions g).mpr (fg.mono_target_l I own))
    obtain_dep ⟨h,hY,Bh⟩ := collapse.1.1.2.2 B hB
    obtain_dep ⟨b,_,hb⟩ := nested.map.projection.2.2 h ((fam h).mpr ⟨hY,dom fg gB Bh⟩)
    exact ⟨b,(sat a b).mpr ⟨f,g,B,h,fa,gB,Bh,hb,read⟩⟩) (by
    intro a _ b c ab ac
    exact (equal ((sat a b).mp ab) ((sat a c).mp ac)).mp rfl) (by
    intro a b _ h
    obtain_dep ⟨_,_,_,f,_,_,_,fb,_⟩ := (sat a b).mp h
    exact nested.map.projection.output_mem_of_pairMember fb)
  have table a b : Rd_entry_d a b i ↔ Nm_power_shift_d Z n κ X D p j q r a b :=
    (graph a b).trans ⟨fun h => (sat a b).mp h.2,fun h =>
      ⟨next.map.projection.output_mem_of_pairMember h.choose_spec.choose_spec.choose_spec.choose_spec.1,(sat a b).mpr h⟩⟩
  have ij : M.IsSetBijectionFromTo I i C' N := ⟨⟨fi,fun a b x ax bx =>
    (equal ((table a x).mp ax) ((table b x).mp bx)).mpr rfl⟩,fun x hx => by
      obtain_dep ⟨f,fx⟩ := (nested.map.range x).mp hx
      obtain_dep ⟨fY,ff⟩ := (fam f).mp (nested.map.projection.input_mem_of_pairMember fx)
      obtain_dep ⟨g,h,B,fg,_,hB,Bf,read⟩ := nm_curry_represent_l Z hZFC hw on hm hd he oldU hs own
        tx src ty dst functions old collapse bij κX κconst κp κj fY ff
      obtain_dep ⟨a,ha,ga⟩ := next.map.projection.2.2 g ((all g).mpr (fn0_function_l kp fg))
      exact ⟨a,ha,(table a x).mpr ⟨g,h,B,f,ga,hB,Bf,fx,read⟩⟩⟩
  have rel a b x y (ax : Rd_entry_d a x i) (by₀ : Rd_entry_d b y i) : Rd_entry_d a b T' ↔ Rd_entry_d x y Q := by
    obtain_dep ⟨f,f',A,u,fa,fA,Au,ux,cf⟩ := (table a x).mp ax
    obtain_dep ⟨g,g',B,v,gb,gB,Bv,vy,cg⟩ := (table b y).mp by₀
    exact (next.relation f g a b fa gb).trans ((compare false fA gB Au Bv cf cg).trans
      (nested.relation u v x y ux vy).symm)
  have iso := smap_of_iso_l I Z hw next.code nested.code ij rel
  obtain_dep ⟨wf,_,Y₁,J₁,e₁,K₁,_,ty₁,dst₁,raw,bJ,_,_,_⟩ :=
    nm_power_collapse_l Z hZFC hw hκ wκ measure mω he wp tx src all next
  obtain_dep ⟨inv,invb,invread⟩ := ZF.exists_inverseBijectionWithPairs Z I ij
  have good := wf_of_map_l Z wf (fn0_of_function_l kp invb.1.1) (fun a b x y ab ax by₀ =>
    (rel x y a b ((invread a x).mp ax) ((invread b y).mp by₀)).mpr ab)
  obtain_dep ⟨j₁,fj,cj⟩ := ZF.exists_compositionFunction Z I invb.1.1 bJ.1.1
  have bj : M.IsSetBijectionFromTo I j₁ N Y₁ := ⟨⟨fj,fun a b x ax bx => by
    obtain_dep ⟨_,u,au,ux⟩ := (cj a x).mp ax
    obtain_dep ⟨_,v,bv,vx⟩ := (cj b x).mp bx
    exact invb.1.2 a b u au ((bJ.1.2 u v x ux vx).symm ▸ bv)⟩,fun x hx => by
    obtain_dep ⟨u,hu,ux⟩ := bJ.2 x hx
    obtain_dep ⟨a,ha,au⟩ := invb.2 u hu
    exact ⟨a,ha,(cj a x).mpr ⟨ha,u,au,ux⟩⟩⟩
  have same a b x (ab : Rd_entry_d a b i) (bx : Rd_entry_d b x j₁) : Rd_entry_d a x J₁ := by
    obtain_dep ⟨_,c,bc,cx⟩ := (cj b x).mp bx
    exact invb.1.1.1.2 b c a bc ((invread b a).mpr ab) ▸ cx
  have read a b x y (ax : Rd_entry_d a x j₁) (by₀ : Rd_entry_d b y j₁) : Rd_entry_d a b Q ↔ M.mem x y := by
    obtain_dep ⟨_,u,au,ux⟩ := (cj a x).mp ax
    obtain_dep ⟨_,v,bv,vy⟩ := (cj b y).mp by₀
    exact (rel u v a b ((invread a u).mp au) ((invread b v).mp bv)).symm.trans
      (raw.member_l (fn0_of_function_l kp bJ.1.1) bJ.1.2 ux vy)
  have graph : Wc_graph_d N Q j₁ := ⟨fj.1.1,fun a x ax => ⟨fj.input_mem_of_pairMember ax,
    fun b hb _ => (fj.2.2 b hb).imp fun _ h => h.2,fun y => by
      refine ⟨fun yx => ?_,fun ⟨b,_,ba,by₀⟩ => (read b a y x by₀ ax).mp ba⟩
      obtain_dep ⟨b,hb,by₀⟩ := bj.2 y (ty₁ x (fj.output_mem_of_pairMember ax) y yx)
      exact ⟨b,hb,(read b a y x by₀ ax).mpr yx,by₀⟩⟩⟩
  have elem := smap_of_iso_l I Z hw nested.code dst₁.1 bj (fun a b x y ax by₀ =>
    (read a b x y ax by₀).trans ⟨fun h => (dst₁.2 x y).mpr ⟨fj.output_mem_of_pairMember ax,
      fj.output_mem_of_pairMember by₀,h⟩,fun h => ((dst₁.2 x y).mp h).2.2⟩)
  -- 旧坐标的投影对应实际正规后继的常值嵌入。
  obtain_dep ⟨a₀,fa,ids⟩ := fn0_identity_l kp n
  have sub : M.MemberSubset n m := fun x hx => (hm x).mpr (Or.inl hx)
  have fa' := fa.mono_target_l sub
  have fn := fn0_function_l kp fa
  have inc : M.IsIncreasingOrdinalSequence I a₀ n := ⟨⟨⟨on,fn.1,fn.2.1⟩,
    fun i hi x ix => ((ids i x).mp ix).2 ▸ on.mem hi⟩,
    fun i _ j _ ij x y ix jy => ((ids j y).mp jy).2 ▸ ((ids i x).mp ix).2 ▸ ij⟩
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨J,hJ⟩ := ZF.exists_powerSet Z E
  obtain_dep ⟨t,ft,values,push⟩ := nm_power_project_l Z hw hκ wκ measure hn mω fa' inc hd he hP hJ vp wp
  have drop s a z (sd : M.mem s D) (ze : M.mem z E) (app : Nm_append_d Z n s a z) : Rd_entry_d z s t := by
    refine (values z s).mpr ⟨ze,(hd s).mp sd,fun i hi => ?_⟩
    obtain_dep ⟨x,hx,ix⟩ := ((hd s).mp sd).2.1 i hi
    exact_pack ⟨i,sub i hi,x,hx,(ids i i).mpr ⟨hi,rfl⟩,(app.2 i x).mpr (Or.inl ix),ix⟩
  have fs f := (functions f).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have gs g := (all g).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  obtain_dep ⟨L,fL,cd⟩ := cp0_projection_l kp ft fs gs
  have comp f g (h : Rd_entry_d f g L) := ((cd f g).mp h).2
  obtain_dep ⟨l,il,lift,_⟩ := rp_full_projection_l I Z hP (FilterZF.maximal_relative_l kp oldU hP)
    (FilterZF.maximal_relative_l kp newU hJ) push old next (fn0_function_l kp fL) comp
  have elm := rp_full_embedding_l hZFC hw src.1 hP oldU newU push old next (fun f => (fs f).mpr)
    (fun g => (gs g).mpr) (fn0_function_l kp fL) comp il lift
  have links a b : Rd_entry_d a b l ↔ ∃ f g, Rd_entry_d f a p ∧ Cp0_d E D X t f g ∧ Rd_entry_d g b q := by
    constructor
    · intro ab
      obtain_dep ⟨f,fp⟩ := (old.map.range a).mp (il.1.input_mem_of_pairMember ab)
      obtain_dep ⟨g,hg,fg⟩ := fL.2.1 f (old.map.projection.input_mem_of_pairMember fp)
      obtain_dep ⟨b',_,gb⟩ := next.map.projection.2.2 g hg
      have eq := il.1.1.2 a b' b (lift f g a b' fg fp gb) ab
      exact ⟨f,g,fp,comp f g fg,eq ▸ gb⟩
    · rintro ⟨f,g,fp,c,gb⟩
      exact lift f g a b ((cd f g).mpr ⟨old.map.projection.input_mem_of_pairMember fp,c⟩) fp gb
  have constants {a b x y : M.Domain} (ab : Rd_entry_d a b l) (ax : Rd_entry_d a x j) (by₀ : Rd_entry_d b y i) :
      ∃ f, M.mem f F ∧ Rs_const_d k.val x f ∧ Rd_entry_d f y r := by
    obtain_dep ⟨f,g,fp,c,gb⟩ := (links a b).mp ab
    have fG := old.map.projection.input_mem_of_pairMember fp
    have gG := next.map.projection.input_mem_of_pairMember gb
    obtain_dep ⟨h,fh,gc⟩ := nm_curry_l Z on hm hd he ((gs g).mp gG) hs
    obtain_dep ⟨B,hB,hp⟩ := old.map.projection.2.2 h ((functions h).mpr (fh.mono_target_l I own))
    obtain_dep ⟨z,zY,Bz⟩ := collapse.1.1.2.2 B hB
    have zF := (fam z).mpr ⟨zY,dom fh hp Bz⟩
    obtain_dep ⟨y',_,zy⟩ := nested.map.projection.2.2 z zF
    have yy := fi.1.2 b y' y ((table b y').mpr ⟨g,h,B,z,gb,hp,Bz,zy,gc⟩) by₀
    refine ⟨z,zF,?_,yy ▸ zy⟩
    apply nm_power_constant_l Z hZFC hw oldU tx src ty dst functions old collapse κX κconst κp fp hp κj ax Bz
    refine ⟨D,oldU.1.2.1,fun s sd => ?_⟩
    obtain_dep ⟨x,_,sx⟩ := ((fs f).mp fG).2.1 s sd
    obtain_dep ⟨h,_,sh⟩ := fh.2.2 s sd
    refine ⟨x,h,sx,sh,fun a ak => ?_⟩
    obtain_dep ⟨z,app,zf⟩ := nm_append_full_l Z on hm ((hd s).mp sd) ak
    have zx := (c.value_l ft ((fs f).mp fG) (drop s a z sd ((he z).mpr zf) app)).mpr sx
    exact ((gc s h).mp sh).2.2 a x |>.mpr ⟨ak,z,app,zx⟩
  obtain_dep ⟨j₀,jb,jr⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  have el := smap_of_iso_l I Z hw dst.1 old.code jb (fun a b x y ax by₀ =>
    (collapse.relation_l I Z hw old.code dst.1 ((jr a x).mp ax) ((jr b y).mp by₀)).symm)
  obtain_dep ⟨s,es,cs⟩ := smap_comp_l I Z el elm
  obtain_dep ⟨h,eh,ch⟩ := smap_comp_l I Z es iso
  obtain_dep ⟨h₁,eh₁,ch₁⟩ := smap_comp_l I Z eh elem
  refine_pack ⟨F,e,r,N,Q,i,t,l,Y₁,K₁,e₁,j₁,J₁,h,h₁,internal,fam,nested,ij,iso,good,ty₁,dst₁,graph,bj,elem,raw,bJ,same,
    table,elm,ft,drop,links,eh,eh₁,?_,?_,ch₁⟩
  · intro a b x y ab ax by₀
    have hx := bij.1.1.output_mem_of_pairMember ax
    exact (ch x y).mpr ⟨hx,b,(cs x b).mpr ⟨hx,a,(jr x a).mpr ax,ab⟩,by₀⟩
  · intro x y
    constructor
    · intro xy
      obtain_dep ⟨hx,b,xb,by₀⟩ := (ch x y).mp xy
      obtain_dep ⟨_,a,xa,ab⟩ := (cs x b).mp xb
      exact ⟨hx,constants ab ((jr x a).mp xa) by₀⟩
    · rintro ⟨hx,f,hf,fc,fy⟩
      obtain_dep ⟨z,_,xz⟩ := eh.1.1.2.2 x hx
      obtain_dep ⟨_,b,xb,bz⟩ := (ch x z).mp xz
      obtain_dep ⟨_,a,xa,ab⟩ := (cs x b).mp xb
      obtain_dep ⟨g,hg,gc,gz⟩ := constants ab ((jr x a).mp xa) bz
      have eq := rs_const_unique_l Z.1 ((fam f).mp hf).2 ((fam g).mp hg).2 fc gc
      exact nested.map.projection.1.2 f z y (eq.symm ▸ gz) fy ▸ xz

end YesMetaZFC.SetTheory.LargeCardinal
