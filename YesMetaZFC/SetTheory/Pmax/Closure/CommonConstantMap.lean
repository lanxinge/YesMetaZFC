import YesMetaZFC.SetTheory.Pmax.Closure.CollapsedRows

/-! # 共同商的实际常值映射和逐公式真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}}

/-- 常值代表及其商类，使用同一个实际函数池和投影。 -/
set_predicate Cl_const0_d / cl_const0_m (δ G P x q) in M using (Extensional M) :=
  ⟪∃ f ∈ G, rd_entry0_sat_l(f,q,P) ∧ ∀ i ∈ δ, rd_entry0_sat_l(i,x,f)⟫

private set_predicate Cl_const_value_d / cl_const_value_m (δ G P C e x y) in M using (Extensional M) :=
  ⟪∃ q ∈ C, Cl_const0_d(δ,G,P,x,q) ∧ rd_entry0_sat_l(q,y,e)⟫

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一个值在共同商只有一个常值类。 -/
theorem cl_const_unique_l {δ X U G P C x q r : M.Domain}
    (K₀ : M.Models KP) (map : Rp_map_d (kp_pair_l K₀) δ X U G P C)
    (h : Cl_const0_d δ G P x q) (k : Cl_const0_d δ G P x r) : q = r := by
  obtain_dep ⟨f,fg,fq,fc⟩ := h
  obtain_dep ⟨g,gg,gr,gc⟩ := k
  have eq := rs_const_unique_l K₀.1 (map.functions f fg) (map.functions g gg) fc gc
  exact map.projection.1.2 f q r fq (eq.symm ▸ gr)

/-- 常值类的成员关系直接由同一超滤子的逐点读值给出。 -/
theorem cl_const_mem_l {δ X U R G c P C T x y q r : M.Domain}
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R) (model : Rp_model_d I δ X U R c G P C T)
    (h : Cl_const0_d δ G P x q) (k : Cl_const0_d δ G P y r) :
    Rd_entry_d q r T ↔ M.mem x y := by
  obtain_dep ⟨f,fg,fq,fc⟩ := h
  obtain_dep ⟨g,gg,gr,gc⟩ := k
  have ff := fn0_function_l K (model.map.functions f fg)
  have gf := fn0_function_l K (model.map.functions g gg)
  refine (model.relation f g q r fq gr).trans ⟨?_,?_⟩
  · rintro ⟨A,au,pt⟩
    obtain_dep ⟨i,ia⟩ := u.proper A au
    obtain_dep ⟨a,_,b,_,if₀,ig,ab⟩ := pt i ia
    have id := u.base.bounds A au i ia
    exact ff.1.2 i a x if₀ (fc i id) ▸ gf.1.2 i b y ig (gc i id) ▸ ((cl_mem_graph_l K rel).mp ab).2.2
  · intro xy
    exact ⟨δ,u.base.top,fun i id =>
      let fx := fc i id
      let gy := gc i id
      ⟨x,ff.output_mem_of_pairMember fx,y,gf.output_mem_of_pairMember gy,fx,gy,
        (cl_mem_graph_l K rel).mpr ⟨ff.output_mem_of_pairMember fx,gf.output_mem_of_pairMember gy,xy⟩⟩⟩

/-- 给定每个源点的实际常值类，以 Δ₀ 函数图构造整个共同嵌入。 -/
theorem cl_constant_map_native_l (K₀ : M.Models KP) {δ X U G P C T V e : M.Domain}
    (classes : ∀ x, M.mem x X → ∃ q, Cl_const0_d δ G P x q)
    (u : Sf_ultra_d X δ U) (map : Rp_map_d (kp_pair_l K₀) δ X U G P C) (iso : Wc_iso_d C T V e) :
    ∃ j, M.IsSetInjectionFromTo (kp_pair_l K₀) j X V ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e := by
  let I₀ := kp_pair_l K₀
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ cl_const_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..))))
      (rd_entry0_delta_l ..)) }
  let ρ : Env M 5 := ⟨fun i => [δ,G,P,C,e].get i,fun _ => δ⟩
  have sat x y : φ.toBinarySchema.denote ρ x y ↔ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e := by
    have read : φ.toBinarySchema.denote ρ x y ↔ Cl_const_value_d δ G P C e x y := readₛ cl_const_value_sat_l K₀.1 ..
    exact read.trans ⟨fun ⟨q,_,xq,qy⟩ => ⟨q,xq,qy⟩,
      fun ⟨q,xq,qy⟩ => ⟨q,(iso.function.bound_l qy).1,xq,qy⟩⟩
  obtain_dep ⟨j,jf,tab⟩ := co_bounded_graph_l K₀ φ ρ (A := X) (B := V)
    (fun x hx => by
      obtain_dep ⟨q,h⟩ := classes x hx
      obtain_dep ⟨y,yV,qy⟩ := iso.function.2.1 q (h.elim fun f h => map.projection.output_mem_of_pairMember h.2.1)
      exact ⟨y,yV,(sat x y).mpr ⟨q,h,qy⟩⟩)
    (fun x _ y z xy xz => by
      obtain_dep ⟨q,xq,qy⟩ := (sat x y).mp xy
      obtain_dep ⟨r,xr,rz⟩ := (sat x z).mp xz
      have eq := cl_const_unique_l K₀ map xq xr
      exact (fn0_function_l K₀ iso.function).1.2 q y z qy (eq.symm ▸ rz))
  have read x y := (tab x y).trans (and_congr_right fun _ => sat x y)
  refine ⟨j,⟨fn0_function_l K₀ jf,?_⟩,read⟩
  intro x y z xz yz
  obtain_dep ⟨_,q,⟨f,fg,fq,fc⟩,qz⟩ := (read x z).mp xz
  obtain_dep ⟨_,r,⟨g,gg,gr,gc⟩,rz⟩ := (read y z).mp yz
  have eq := (iso.bijection_l K₀).1.2 q r z qz rz
  obtain_dep ⟨A,au,pt⟩ := (rp_kernel_l I₀ K₀.1 u.base map fq gr).mp eq
  obtain_dep ⟨i,ia⟩ := u.proper A au
  obtain_dep ⟨a,_,if₀,ig⟩ := pt i ia
  have id := u.base.bounds A au i ia
  exact ((fn0_function_l K₀ (map.functions f fg)).1.2 i x a (fc i id) if₀).trans
    ((fn0_function_l K₀ (map.functions g gg)).1.2 i a y ig (gc i id))

/-- 整个共同源的常值嵌入是实际单射图。 -/
theorem cl_constant_map_l {δ X U G P C T V e : M.Domain}
    (cover : Cl_kp_cover_d Z X) (δX : M.mem δ X)
    (u : Sf_ultra_d X δ U) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (map : Rp_map_d I δ X U G P C) (iso : Wc_iso_d C T V e) :
    ∃ j, M.IsSetInjectionFromTo I j X V ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e := by
  apply cl_constant_map_native_l K ?_ u map iso
  intro x hx
  obtain_dep ⟨f,fX,ff,fc⟩ := cl_constant_cover_l Z cover δX hx
  have fg := (pool f).mpr ⟨fX,ff⟩
  obtain_dep ⟨q,_,fq⟩ := map.projection.2.2 f fg
  exact ⟨q,f,fg,fq,fun i hi => (fc i x).mpr ⟨hi,rfl⟩⟩

/-- 在一个传递行与其共同坍塌后的传递像中，常值实参的原生真值逐公式保持。 -/
theorem cl_const_row_truth_l {ω δ X Y S c U R G o P C T W A a L σ j V e : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X)
    (src : Smem_d I c Y S) (tr : M.TransitiveSet Y) (dst : Smem_d I a A L)
    (yX : M.mem Y X) (δX : M.mem δ X) (u : Sf_ultra_d X δ U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (ne : ∃ x, M.mem x W) (iso : Wc_iso_d W T A σ)
    (keep : ∀ x y, Rd_entry_d x y σ → Rd_entry_d x y e) (big : Wc_iso_d C T V e)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n)
    (η : Env (smdl_structure_l I (R := L) dst.1.2.1) n)
    (edge : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let Q := smdl_structure_l I (R := T) ne
  let D := smdl_structure_l I (R := L) dst.1.2.1
  have vals (i : Fin n) : ∃ f q, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f q P ∧
      (∀ s, M.mem s δ → Rd_entry_d s (ρ.bound i).val f) ∧ M.mem q W ∧ Rd_entry_d q (η.bound i).val σ := by
    obtain_dep ⟨f,q,fg,ff,fq,fv⟩ := cl_common_constant_class_l Z hw cover yX δX (ρ.bound i).property pool model.map
    have point s (hs : M.mem s δ) := (fv s _).mpr ⟨hs,rfl⟩
    have fc : Cl_const0_d δ G P (ρ.bound i).val q := ⟨f,fg,fq,point⟩
    have qw := (row q).mpr ⟨f,fg,ff,fq⟩
    obtain_dep ⟨x,_,qx⟩ := iso.function.2.1 q qw
    obtain_dep ⟨_,r,cr,ry⟩ := (read _ _).mp (edge i)
    have eq := cl_const_unique_l K model.map fc cr
    have eq' := (fn0_function_l K big.function).1.2 q x (η.bound i).val (keep q x qx) (eq.symm ▸ ry)
    exact_pack ⟨f,q,fg,ff,fq,point,qw,eq' ▸ qx⟩
  obtain_dep ⟨f,vals⟩ := Classical.axiomOfChoice vals
  obtain_dep ⟨q,vals⟩ := Classical.axiomOfChoice vals
  let v : Fin n → Q.Domain := fun i => ⟨q i,(vals i).2.2.2.2.1⟩
  have anchor := ne
  obtain_dep ⟨b,bW⟩ := anchor
  let ξ : Env Q n := ⟨v,fun _ => ⟨b,bW⟩⟩
  have val x := iso.function.2.1 (x : Q.Domain).val x.property
  let g (x : Q.Domain) : D.Domain := ⟨Classical.choose (val x),(Classical.choose_spec (val x)).1⟩
  have e₁ x : Rd_entry_d x.val (g x).val σ := (Classical.choose_spec (val x)).2
  have onto : Function.Surjective g := by
    intro x
    obtain_dep ⟨q,qw,qx⟩ := iso.onto x.val x.property
    let y : Q.Domain := ⟨q,qw⟩
    exact ⟨y,Subtype.ext ((fn0_function_l K iso.function).1.2 q _ _ (e₁ y) qx)⟩
  have mem (x y : Q.Domain) : Q.mem x y ↔ D.mem (g x) (g y) :=
    (iso.member x.val x.property y.val y.property (g x).val (g x).property (g y).val (g y).property (e₁ x) (e₁ y)).trans
      (smem_member_l I dst.1 dst.2 (g x) (g y)).symm
  refine (cl_common_constant_truth_l Z hw cover src tr yX δX u rel pool model row ne φ cl ρ ξ f
    (fun i => (vals i).1) (fun i => (vals i).2.1) (fun i => (vals i).2.2.1)
    (fun i => (vals i).2.2.2.1)).trans ((formula_image_l g onto mem φ ξ).trans ?_)
  exact Formula.closed_env_l φ cl (funext fun i => Subtype.ext
    ((fn0_function_l K iso.function).1.2 _ _ _ (e₁ (v i)) (vals i).2.2.2.2.2))

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM

/-- 有限个商的源参数可置入同一个具有分离的原工作行。 -/
theorem Cl_limit_row_table_d.kp_cover_l {ω Ω z δ a E F N J X : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) : Cl_kp_cover_d Z₀ X := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  exact cl_kp_cover_chain_l Z₀ (hw.isOrdinal (ZF.modelsKP Z₀)) ⟨i,iw⟩ h.models.1 h.models.2 h.union
    (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) (fun l Y ly => by
      obtain_dep ⟨J',ll⟩ := (h.ideals.2 l).mp ((h.models.2 l).mpr ⟨Y,ly⟩)
      obtain_dep ⟨c,R,B,src,sep,_⟩ := h.theory l Y J' ly ll
      exact_pack ⟨c,R,src.transitive,src.model,src.kp,sep⟩)

/-- 对任意有限组实参，实际共同常值图双向保持背景的有界真值。 -/
theorem Cl_limit_row_table_d.common_delta_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B V e j : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d (kp_pair_l (ZF.modelsKP Z₀)) δ X U R c G P C T)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B) (big : Wc_iso_d C T V e)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (bounded : φ.IsDelta0)
    (ρ η : Env M n) (edges : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let I₀ := kp_pair_l (ZF.modelsKP Z₀)
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  have args x (hx : x ∈ List.ofFn ρ.bound) : M.mem x X := by
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hx
    exact ((read _ _).mp (edges l)).1
  obtain_dep ⟨l,W,lω,lw,own⟩ := cl_chain_finite_row_l (ZF.modelsKP Z₀) (hw.isOrdinal (ZF.modelsKP Z₀)) ⟨i,iw⟩
    h.models.1 h.models.2 h.union (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) _ args
  obtain_dep ⟨J',lj⟩ := (h.ideals.2 l).mp lω
  obtain_dep ⟨d,S,Q,work,_⟩ := h.theory l W J' lw lj
  obtain_dep ⟨s,sl,sω⟩ := hw.1.2 l lω
  obtain ⟨W₀,sw⟩ := (h.models.2 s).mp sω
  obtain ⟨J₀,sj⟩ := (h.ideals.2 s).mp sω
  have wX := (h.union W).mpr ⟨s,sω,W₀,sw,(h.link sl.predecessor_mem lw lj sw sj).1⟩
  have δX := (h.union δ).mpr ⟨l,lω,W,lw,work.kappa_mem⟩
  obtain_dep ⟨W',lw'⟩ := (raw.function.2 l).mp lω
  obtain_dep ⟨_,_,A,σ,_,_,_,iso,keep⟩ := raw.collapsed_row_l hw h big lw lw'
  have ne : ∃ x, M.mem x W' := ⟨b,(raw.critical l W' lw').2.1⟩
  obtain_dep ⟨u₀,uA,_⟩ := iso.function.2.1 b (raw.critical l W' lw').2.1
  obtain_dep ⟨d',S',model',mem'⟩ := smdl_membership_l I₀ Z₀ ⟨u₀,uA⟩
  have dst : Smem_d I₀ d' A S' := ⟨model',mem'⟩
  have target t : M.mem (η.bound t) A := by
    have xW := own (ρ.bound t) (List.mem_ofFn.mpr ⟨t,rfl⟩)
    obtain_dep ⟨f,q,fg,ff,fq,point⟩ := cl_common_constant_class_l Z₀ hw (cl_work_cover_chain_l CM hw h)
      wX δX xW pool model.map
    have qw := ((raw.read l W W' lw lw').2 q).mpr ⟨f,fg,ff,fq⟩
    obtain_dep ⟨y,hy,qy⟩ := iso.function.2.1 q qw
    obtain_dep ⟨_,r,old,ry⟩ := (read _ _).mp (edges t)
    have eq := cl_const_unique_l (ZF.modelsKP Z₀) model.map
      (show Cl_const0_d δ G P (ρ.bound t) q from ⟨f,fg,fq,fun i hi => (point i _).mpr ⟨hi,rfl⟩⟩) old
    exact (fn0_function_l (ZF.modelsKP Z₀) big.function).1.2 q y (η.bound t)
      ((keep q y).mp qy).2 (eq.symm ▸ ry) ▸ hy
  let ρ₀ : Env (smdl_structure_l I₀ (R := S) work.model.1.2.1) n :=
    ⟨fun i => ⟨ρ.bound i,own _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩,fun _ => ⟨δ,work.kappa_mem⟩⟩
  let η₀ : Env (smdl_structure_l I₀ (R := S') dst.1.2.1) n :=
    ⟨fun i => ⟨η.bound i,target i⟩,fun _ => ⟨u₀,uA⟩⟩
  have src : Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l Subtype.val ρ₀) φ :=
    Formula.closed_env_l φ closed rfl
  have dest : Formula.satisfies (image_env_l Subtype.val η₀) φ ↔ Formula.satisfies η φ :=
    Formula.closed_env_l φ closed rfl
  exact src.trans
    ((smem_delta_image_l I₀ work.model work.transitive bounded ρ₀).symm.trans
      ((cl_const_row_truth_l Z₀ hw (cl_work_cover_chain_l CM hw h) work.model work.transitive dst
        wX δX u rel pool model (raw.read l W W' lw lw').2 ne iso
        (fun x y xy => ((keep x y).mp xy).2) big read φ closed ρ₀ η₀ edges).trans
        ((smem_delta_image_l I₀ dst iso.transitive bounded η₀).trans dest)))

end YesMetaZFC.SetTheory.Pmax
