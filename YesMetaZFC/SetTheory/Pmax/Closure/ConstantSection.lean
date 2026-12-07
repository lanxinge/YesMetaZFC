import YesMetaZFC.SetTheory.Pmax.Closure.CommonLos

/-! # 共同正规商固定旧可数传递域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 工作行的原 Hartogs 高度严格高于自然数。避开该行理想的共同滤子因此含自然数以上的尾集。 -/
theorem cl_work_omega_tail_l {ω δ X U d W T J Q : M.Domain}
    (hw : M.IsOmega ω) (work : Co_row_d Z ω d W T δ J Q) (ωW : M.mem ω W)
    (nw : (smdl_structure_l I (R := T) work.model.1.2.1).IsOmega ⟨ω,ωW⟩)
    (height : (smdl_structure_l I (R := T) work.model.1.2.1).IsHartogsNumber
      (kp_pair_l work.kp) ⟨δ,work.kappa_mem⟩ ⟨ω,ωW⟩)
    (sub : M.MemberSubset W X) (u : Sf_ultra_d X δ U)
    (avoid : ∀ A, M.mem A J → ¬ M.mem A U) :
    M.mem ω δ ∧ ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem ω i := by
  let L := smdl_structure_l I (R := T) work.model.1.2.1
  let o : L.Domain := ⟨ω,ωW⟩
  let k : L.Domain := ⟨δ,work.kappa_mem⟩
  let j : L.Domain := ⟨J,work.ideal_mem⟩
  have mem := smem_member_l I work.model.1 work.model.2
  let φ : BinarySchema 1 := {code := closedₛ Formula.extensionalEq .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have read x y : φ.denote ρ x y ↔ y = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fW,ff,hf⟩ := sc_uniform_source_l Z hw work.transitive work.model work.theory φ (by
    simp only [schema_read, φ]
    exact .atom ..)
    ρ (fun _ => ωW) ωW ωW (fun x hx => ⟨x,hx,(read x x).mpr rfl⟩)
  have fi : M.IsSetInjectionFromTo I f ω ω := ⟨fn0_function_l K ff,fun x y n xn yn =>
    ((read x n).mp (hf x n xn)).symm.trans ((read y n).mp (hf y n yn))⟩
  have ok : L.mem o k := (height.2 o (nw.isOrdinal work.kp)).mpr
    ⟨⟨f,fW⟩,(co_injection_inside_l Z work.model work.transitive work.kp ωW ωW fW).mpr fi⟩
  have lim := co_hartogs_omega_limit_l work.kp nw height
  obtain_dep ⟨H,hH,ht⟩ := oc_tail_club_l work.kp lim ok
  have out := (oc_club_transfer_l Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I work.model work.transitive) k H).mpr hH
  have bounded : Id_bounded_d k j := fun a ak => (mem a j).mpr (work.bounded a.val ((mem a k).mp ak))
  have hU := cl_ultra_row_club_l Z work.model work.transitive work.kp lim work.ideal.1 bounded work.normal
    sub u avoid H.property out
  refine ⟨(mem o k).mp ok,H.val,hU,fun i ih => ?_⟩
  let t : L.Domain := ⟨i,work.transitive H.val H.property i ih⟩
  exact (mem o t).mp ((ht t).mp ((mem t H).mpr ih)).2

/-- 压低到自然数的实际编号函数在大集上回归。故旧可数集合的每个商成员都有旧常值代表。 -/
theorem cl_constant_predecessor_l {ω δ X U R a e f g : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X)
    (base : Base_d δ U) (proper : ∀ A, M.mem A U → ∃ i, M.mem i A)
    (inSource : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (tail : ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem ω i)
    (ord : M.IsOrdinal δ) (ωδ : M.mem ω δ)
    (rel : Rd_fun_d .mem X X X R) (δX : M.mem δ X) (aX : M.mem a X) (eX : M.mem e X)
    (count : M.IsSetInjectionFromTo I e a ω) (fX : M.mem f X)
    (gf : Fn0_d δ X g) (gc : ∀ i, M.mem i δ → Rd_entry_d i a g)
    (below : Rp_rel_d I X U R f g) :
    ∃ y, M.mem y a ∧ ∃ B, M.mem B U ∧ ∀ i, M.mem i B → Rd_entry_d i y f := by
  obtain_dep ⟨A,aU,lt⟩ := below
  obtain_dep ⟨H,hU,large⟩ := tail
  obtain_dep ⟨D,dU,dA,dH⟩ := base.meet A H aU hU
  have ωX : M.mem ω X := by
    obtain_dep ⟨W,_,_,_,_,sub,own,work⟩ := cover [δ] (by simpa using δX)
    exact sub ω (work.transitive δ (own δ (by simp)) ω ωδ)
  obtain_dep ⟨W,c,T,J,Q,sub,own,work⟩ := cover [ω,a,e,f,D]
    (by simpa using ⟨ωX,aX,eX,fX,inSource D dU⟩)
  let φ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m .newest (.bound 1) (.bound 5))) }
  let ρ : Env M 3 := ⟨fun l => [a,f,e].get l,fun _ => a⟩
  have sat i n : φ.denote ρ i n ↔ ∃ y, M.mem y a ∧ Rd_entry_d i y f ∧ Rd_entry_d y n e := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  have get i (id : M.mem i D) : ∃ y, M.mem y a ∧ Rd_entry_d i y f := by
    have iδ := base.bounds D dU i id
    obtain_dep ⟨y,_,x,_,iy,ix,yx⟩ := lt i (dA i id)
    have eq := (fn0_function_l K gf).1.2 i x a ix (gc i iδ)
    exact ⟨y,eq ▸ ((cl_mem_graph_l K rel).mp yx).2.2,iy⟩
  obtain_dep ⟨r,rW,rf,read⟩ := sc_uniform_source_l Z hw work.transitive work.model work.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) ρ
    (Fin.cases (own a (by simp)) (Fin.cases (own f (by simp)) (Fin.cases (own e (by simp)) (fun i => i.elim0))))
    (own D (by simp)) (own ω (by simp)) (fun i id => by
      obtain_dep ⟨y,ya,iy⟩ := get i id
      obtain_dep ⟨n,nω,yn⟩ := count.1.2.2 y ya
      exact ⟨n,nω,(sat i n).mpr ⟨y,ya,iy,yn⟩⟩)
  have rδ := rf.mono_target_l (ord.transitive ω ωδ)
  obtain_dep ⟨n,_,B,bU,_,hit⟩ := norm D r dU (sub r rW) rδ
    (fun i n ir => (ord.mem (base.bounds D dU i (rf.bound_l ir).1)).transitive ω
      (large i (dH i (rf.bound_l ir).1)) n (rf.bound_l ir).2)
  obtain_dep ⟨i,ib⟩ := proper B bU
  obtain_dep ⟨y,ya,_,yn⟩ := (sat i n).mp (read i n (hit i ib))
  refine ⟨y,ya,B,bU,fun j jb => ?_⟩
  obtain_dep ⟨x,_,jx,xn⟩ := (sat j n).mp (read j n (hit j jb))
  exact count.2 x y n xn yn ▸ jx

/-- 整个旧可数传递域是其常值类的实际坍塌像。坍塌图逐点读回原常值代表。 -/
theorem cl_constant_section_l {ω δ X U R G c P C T a e g b : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X)
    (base : Base_d δ U) (proper : ∀ A, M.mem A U → ∃ i, M.mem i A)
    (inSource : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (tail : ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem ω i)
    (ord : M.IsOrdinal δ) (ωδ : M.mem ω δ)
    (rel : Rd_fun_d .mem X X X R) (δX : M.mem δ X) (aX : M.mem a X) (eX : M.mem e X)
    (count : M.IsSetInjectionFromTo I e a ω) (tr : M.TransitiveSet a)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (gb : Rd_entry_d g b P)
    (gc : ∀ i y, Rd_entry_d i y g ↔ M.mem i δ ∧ y = a) :
    ∃ D F, (∀ x, M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T) ∧ Wc_iso_d D T a F ∧
      ∀ x y, Rd_entry_d x y F ↔ M.mem x D ∧ M.mem y a ∧
        ∃ f, Rd_entry_d f x P ∧ ∀ i, M.mem i δ → Rd_entry_d i y f := by
  let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let η : Env M 2 := ⟨Fin.cases b (fun _ => T),fun _ => T⟩
  obtain_dep ⟨D,cut⟩ := ZF.separation_exists_d Z ψ η C
  have below x : M.mem x D ↔ M.mem x C ∧ Rd_entry_d x b T :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have fn {f x} (fx : Rd_entry_d f x P) := model.map.functions f (model.map.projection.input_mem_of_pairMember fx)
  have ca i (hi : M.mem i δ) := (gc i a).mpr ⟨hi,rfl⟩
  have hit {f h x z y v} (fx : Rd_entry_d f x P) (hz : Rd_entry_d h z P)
      (cf : ∀ i, M.mem i δ → Rd_entry_d i y f) (ch : ∀ i, M.mem i δ → Rd_entry_d i v h) :
      Rd_entry_d x z T ↔ M.mem y v := by
    constructor
    · intro xz
      obtain_dep ⟨A,aU,s⟩ := (model.relation f h x z fx hz).mp xz
      obtain_dep ⟨i,ia⟩ := proper A aU
      have id := base.bounds A aU i ia
      obtain_dep ⟨y',_,v',_,iy,iv,h⟩ := s i ia
      have ey := (fn0_function_l K (fn fx)).1.2 i y' y iy (cf i id)
      have ev := (fn0_function_l K (fn hz)).1.2 i v' v iv (ch i id)
      exact ey ▸ ev ▸ ((cl_mem_graph_l K rel).mp h).2.2
    · intro yv
      exact (model.relation f h x z fx hz).mpr ⟨δ,base.top,fun i id =>
        ⟨y,((fn fx).bound_l (cf i id)).2,v,((fn hz).bound_l (ch i id)).2,cf i id,ch i id,
          (cl_mem_graph_l K rel).mpr ⟨((fn fx).bound_l (cf i id)).2,((fn hz).bound_l (ch i id)).2,yv⟩⟩⟩
  have choose y (ya : M.mem y a) : ∃ f x, M.mem x D ∧ Rd_entry_d f x P ∧
      ∀ i, M.mem i δ → Rd_entry_d i y f := by
    obtain_dep ⟨f,x,_,_,fx,h⟩ := cl_common_constant_class_l Z hw cover aX δX ya pool model.map
    have cf i (id : M.mem i δ) := (h i y).mpr ⟨id,rfl⟩
    exact ⟨f,x,(below x).mpr ⟨model.map.projection.output_mem_of_pairMember fx,(hit fx gb cf ca).mpr ya⟩,fx,cf⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
    (Formula.forallMem (.bound 3) (rd_entry0_m .newest (.bound 2) (.bound 1))))}
  let ρ : Env M 2 := ⟨Fin.cases δ (fun _ => P),fun _ => P⟩
  have sat x y : φ.denote ρ x y ↔ ∃ f, Rd_entry_d f x P ∧ ∀ i, M.mem i δ → Rd_entry_d i y f := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have same {x z y v} (hx : φ.denote ρ x y) (hy : φ.denote ρ z v) :
      (x = z → y = v) ∧ (y = v → x = z) := by
    obtain_dep ⟨f,fx,cf⟩ := (sat x y).mp hx
    obtain_dep ⟨h,hz,ch⟩ := (sat z v).mp hy
    have ker := rp_kernel_l I Z.1 base model.map fx hz
    constructor
    · intro eq
      obtain_dep ⟨A,aU,agree⟩ := ker.mp eq
      obtain_dep ⟨i,ia⟩ := proper A aU
      obtain_dep ⟨t,_,it,it'⟩ := agree i ia
      have id := base.bounds A aU i ia
      exact ((fn0_function_l K (fn fx)).1.2 i y t (cf i id) it).trans
        ((fn0_function_l K (fn hz)).1.2 i t v it' (ch i id))
    · intro eq
      exact ker.mpr ⟨δ,base.top,fun i id => ⟨y,((fn fx).bound_l (cf i id)).2,cf i id,eq.symm ▸ ch i id⟩⟩
  obtain_dep ⟨F,fF,tab⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := a)
    (fun x xd => by
      obtain_dep ⟨f,fx⟩ := (model.map.range x).mp ((below x).mp xd).1
      obtain_dep ⟨y,ya,B,bu,fy⟩ := cl_constant_predecessor_l Z hw cover base proper inSource norm tail ord ωδ rel δX aX eX
        count ((pool f).mp (model.map.projection.input_mem_of_pairMember fx)).1 (fn gb) ca
        ((model.relation f g x b fx gb).mp ((below x).mp xd).2)
      obtain_dep ⟨q,z,_,qz,cy⟩ := choose y ya
      have eq := (rp_kernel_l I Z.1 base model.map fx qz).mpr ⟨B,bu,fun i ib =>
        ⟨y,((fn fx).bound_l (fy i ib)).2,fy i ib,cy i (base.bounds B bu i ib)⟩⟩
      exact ⟨y,(sat x y).mpr ⟨q,eq.symm ▸ qz,cy⟩⟩)
    (fun _ _ _ _ h h' => (same h h').1 rfl)
    (fun x y xd h => by
      obtain_dep ⟨f,fx,cf⟩ := (sat x y).mp h
      exact (hit fx gb cf ca).mp ((below x).mp xd).2)
  have read x y : Rd_entry_d x y F ↔ M.mem x D ∧ M.mem y a ∧
      ∃ f, Rd_entry_d f x P ∧ ∀ i, M.mem i δ → Rd_entry_d i y f := by
    exact ⟨fun h => ⟨((tab x y).mp h).1,fF.output_mem_of_pairMember h,(sat x y).mp ((tab x y).mp h).2⟩,
      fun ⟨xd,_,h⟩ => (tab x y).mpr ⟨xd,(sat x y).mpr h⟩⟩
  refine ⟨D,F,below,⟨tr,fn0_of_function_l K fF,?_,?_,?_⟩,read⟩
  · intro y ya
    obtain_dep ⟨f,x,xd,fx,cf⟩ := choose y ya
    exact ⟨x,xd,(read x y).mpr ⟨xd,ya,f,fx,cf⟩⟩
  · intro x _ z _ y _ xy zy
    exact (same ((tab x y).mp xy).2 ((tab z y).mp zy).2).2 rfl
  · intro x _ z _ y _ v _ xy zv
    obtain_dep ⟨_,_,f,fx,cf⟩ := (read x y).mp xy
    obtain_dep ⟨_,_,h,hz,ch⟩ := (read z v).mp zv
    exact hit fx hz cf ch

end YesMetaZFC.SetTheory.Pmax
