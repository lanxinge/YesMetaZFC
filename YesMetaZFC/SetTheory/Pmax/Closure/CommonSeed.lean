import YesMetaZFC.SetTheory.Pmax.Closure.CommonConstantMap

/-! # 同一次共同超幂的实际旧临界点与测度种子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 任意工作行的实际尾 club 都进入避开该行理想的共同超滤子。 -/
theorem cl_work_tail_l {ω δ X U d W T J Q : M.Domain}
    (work : Co_row_d Z ω d W T δ J Q) (sub : M.MemberSubset W X)
    (u : Sf_ultra_d X δ U) (avoid : ∀ A, M.mem A J → ¬ M.mem A U)
    {n : M.Domain} (nδ : M.mem n δ) :
    ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i := by
  let L := smdl_structure_l I (R := T) work.model.1.2.1
  let k : L.Domain := ⟨δ,work.kappa_mem⟩
  let j : L.Domain := ⟨J,work.ideal_mem⟩
  let a : L.Domain := ⟨n,work.transitive δ k.property n nδ⟩
  let ρ : Env L 1 := ⟨fun _ => k,fun _ => k⟩
  let η : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  have mem := smem_member_l I work.model.1 work.model.2
  have lim : L.IsLimitOrdinal k := (KP.limit0_sat_l work.kp ρ (.bound 0)).mp
    ((smem_delta_image_l I work.model work.transitive (KP.limit0_delta_l (.bound 0)) ρ).mpr
      ((KP.limit0_sat_l K η (.bound 0)).mpr work.limit))
  obtain_dep ⟨H,club,ht⟩ := oc_tail_club_l work.kp lim ((mem a k).mpr nδ)
  have out := (oc_club_transfer_l Subtype.val (fun _ _ h => Subtype.ext h)
    (smem_full_l I work.model work.transitive) k H).mpr club
  have small : Id_bounded_d k j := fun b bk => (mem b j).mpr (work.bounded b.val ((mem b k).mp bk))
  refine ⟨H.val,cl_ultra_row_club_l Z work.model work.transitive work.kp lim work.ideal.1 small work.normal
    sub u avoid H.property out,fun i hi => ?_⟩
  let t : L.Domain := ⟨i,work.transitive H.val H.property i hi⟩
  exact (mem a t).mp ((ht t).mp ((mem t H).mpr hi)).2

/-- 恒等函数是原并模型中的实际代表，可直接进入已有共同商。 -/
theorem cl_seed_class_l {ω δ X U G P C : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X) (δX : M.mem δ X)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (map : Rp_map_d I δ X U G P C) :
    ∃ f d, Fn0_d δ δ f ∧ Rd_entry_d f d P ∧ ∀ i, M.mem i δ → Rd_entry_d i i f := by
  obtain_dep ⟨W,c,S,J,Q,sub,_,work⟩ := cover [δ] (by simpa using δX)
  let φ : BinarySchema 1 := {code := closedₛ Formula.extensionalEq .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => δ,fun _ => δ⟩
  have sat x y : φ.denote ρ x y ↔ y = x := readₛ Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  obtain_dep ⟨f,fW,fn,read⟩ := sc_uniform_source_l Z hw work.transitive work.model work.theory φ (by
    simp only [schema_read, φ]
    exact .atom ..)
    ρ (fun _ => work.kappa_mem) work.kappa_mem work.kappa_mem (fun x hx => ⟨x,hx,(sat x x).mpr rfl⟩)
  have into : M.MemberSubset δ X := fun x hx => sub x (work.transitive δ work.kappa_mem x hx)
  obtain_dep ⟨d,_,fd⟩ := map.projection.2.2 f ((pool f).mpr ⟨sub f fW,fn.mono_target_l into⟩)
  refine ⟨f,d,fn,fd,fun i hi => ?_⟩
  obtain_dep ⟨y,_,iy⟩ := fn.2.1 i hi
  exact (sat i y).mp (read i y iy) ▸ iy

/-- 共同种子以下恰是旧序数的常值类。正规性应用于工作行内实际限制后的函数。 -/
theorem cl_seed_below_l {ω δ X U G P C R c T f d : M.Domain}
    (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X) (kp : Cl_kp_cover_d Z X)
    (δX : M.mem δ X) (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (tail : ∀ n, M.mem n δ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem n i)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (rel : Rd_fun_d .mem X X X R) (model : Rp_model_d I δ X U R c G P C T)
    (fd : Rd_entry_d f d P) (id : ∀ i, M.mem i δ → Rd_entry_d i i f) {q : M.Domain} (qc : M.mem q C) :
    Rd_entry_d q d T ↔ ∃ n, M.mem n δ ∧ Cl_const0_d δ G P n q := by
  have ff := model.map.functions f (model.map.projection.input_mem_of_pairMember fd)
  constructor
  · intro h
    obtain_dep ⟨g,gq⟩ := (model.map.range q).mp qc
    have gg := model.map.projection.input_mem_of_pairMember gq
    obtain_dep ⟨A,au,pt⟩ := (model.relation g f q d gq fd).mp h
    obtain_dep ⟨W,c₀,S,J,Q,into,own,work⟩ := cover [A,g] (by simpa using ⟨sub A au,((pool g).mp gg).1⟩)
    have restrict i (hi : M.mem i A) : ∃ n, M.mem n i ∧ Rd_entry_d i n g := by
      obtain_dep ⟨n,_,j,_,in₀,ij,nj⟩ := pt i hi
      have e := (fn0_function_l K ff).1.2 i j i ij (id i (u.base.bounds A au i hi))
      exact ⟨n,e ▸ ((cl_mem_graph_l K rel).mp nj).2.2,in₀⟩
    let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
    let ρ : Env M 1 := ⟨fun _ => g,fun _ => g⟩
    have sat i n : φ.denote ρ i n ↔ Rd_entry_d i n g := readₛ rd_entry0_sat_l Z.1 ..
    obtain_dep ⟨r,rW,rf,read⟩ := sc_uniform_source_l Z hw work.transitive work.model work.theory φ
      (by
        simp only [schema_read, φ]
        exact rd_entry0_delta_l ..) ρ (fun _ => own g (by simp)) (own A (by simp)) work.kappa_mem (fun i hi => by
        obtain_dep ⟨n,ni,ig⟩ := restrict i hi
        exact ⟨n,work.limit.1.transitive i (u.base.bounds A au i hi) n ni,(sat i n).mpr ig⟩)
    obtain_dep ⟨n,nδ,B,bu,_,hit⟩ := norm A r au (into r rW) rf (fun i n ir => by
      obtain_dep ⟨m,mi,ig⟩ := restrict i (rf.bound_l ir).1
      exact (fn0_function_l K (model.map.functions g gg)).1.2 i m n ig ((sat i n).mp (read i n ir)) ▸ mi)
    have nX := into n (work.transitive δ work.kappa_mem n nδ)
    obtain_dep ⟨g₀,gX,gf,gc⟩ := cl_constant_cover_l Z kp δX nX
    have fg := (pool g₀).mpr ⟨gX,gf⟩
    obtain_dep ⟨q₀,_,g₀q⟩ := model.map.projection.2.2 g₀ fg
    have eq := (rp_kernel_l I Z.1 u.base model.map gq g₀q).mpr ⟨B,bu,fun i ib =>
      ⟨n,nX,(sat i n).mp (read i n (hit i ib)),(gc i n).mpr ⟨u.base.bounds B bu i ib,rfl⟩⟩⟩
    exact_pack ⟨n,nδ,g₀,fg,eq.symm ▸ g₀q,fun i hi => (gc i n).mpr ⟨hi,rfl⟩⟩
  · rintro ⟨n,nδ,g,gg,gq,gc⟩
    obtain_dep ⟨A,au,above⟩ := tail n nδ
    exact (model.relation g f q d gq fd).mpr ⟨A,au,fun i hi =>
      let hiδ := u.base.bounds A au i hi
      let nX := ((model.map.functions g gg).bound_l (gc i hiδ)).2
      let iX := (ff.bound_l (id i hiδ)).2
      ⟨n,nX,i,iX,gc i hiδ,id i hiδ,(cl_mem_graph_l K rel).mpr ⟨nX,iX,above i hi⟩⟩⟩

/-- 种子属于一个旧子集的常值像，当且仅当它属于原共同测度。 -/
theorem cl_seed_measure_l {δ X U R G c P C T f d A q : M.Domain}
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R) (model : Rp_model_d I δ X U R c G P C T)
    (fd : Rd_entry_d f d P) (id : ∀ i, M.mem i δ → Rd_entry_d i i f)
    (aX : M.mem A X) (aδ : M.MemberSubset A δ) (h : Cl_const0_d δ G P A q) :
    Rd_entry_d d q T ↔ M.mem A U := by
  obtain_dep ⟨g,gg,gq,gc⟩ := h
  have ff := fn0_function_l K (model.map.functions f (model.map.projection.input_mem_of_pairMember fd))
  have gf := fn0_function_l K (model.map.functions g gg)
  refine (model.relation f g d q fd gq).trans ⟨?_,?_⟩
  · rintro ⟨B,bu,pt⟩
    refine u.upward B A bu aX aδ (fun i hi => ?_)
    obtain_dep ⟨x,_,y,_,ix,iy,xy⟩ := pt i hi
    have iδ := u.base.bounds B bu i hi
    exact ff.1.2 i x i ix (id i iδ) ▸ gf.1.2 i y A iy (gc i iδ) ▸ ((cl_mem_graph_l K rel).mp xy).2.2
  · intro au
    exact ⟨A,au,fun i hi =>
      let iδ := aδ i hi
      let iX := ff.output_mem_of_pairMember (id i iδ)
      ⟨i,iX,A,aX,id i iδ,gc i iδ,(cl_mem_graph_l K rel).mpr ⟨iX,aX,hi⟩⟩⟩

/-- 使用同一份共同坍塌，恒等种子的实际值是旧 `δ`，旧 `δ` 以下的常值类逐点固定。 -/
theorem cl_seed_collapse_l {δ X U R G c P C T f d V e : M.Domain}
    (wf : WellFounded M.mem) (kp : Cl_kp_cover_d Z X) (δX : M.mem δ X) (ord : M.IsOrdinal δ)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (iso : Wc_iso_d C T V e)
    (fd : Rd_entry_d f d P) (id : ∀ i, M.mem i δ → Rd_entry_d i i f)
    (below : ∀ q, M.mem q C → (Rd_entry_d q d T ↔ ∃ n, M.mem n δ ∧ Cl_const0_d δ G P n q)) :
    Rd_entry_d d δ e ∧ ∀ n, M.mem n δ → ∀ q, Cl_const0_d δ G P n q → Rd_entry_d q n e := by
  have dc := model.map.projection.output_mem_of_pairMember fd
  obtain_dep ⟨W,_,_,into,own,tr,_,_,_⟩ := kp [δ] (by simpa using δX)
  have constants {n} (nδ : M.mem n δ) : ∃ q, Cl_const0_d δ G P n q := by
    obtain_dep ⟨g,gX,gf,gc⟩ := cl_constant_cover_l Z kp δX (into n (tr δ (own δ (by simp)) n nδ))
    have gg := (pool g).mpr ⟨gX,gf⟩
    obtain_dep ⟨q,_,gq⟩ := model.map.projection.2.2 g gg
    exact ⟨q,g,gg,gq,fun i hi => (gc i n).mpr ⟨hi,rfl⟩⟩
  have range {n q} (h : Cl_const0_d δ G P n q) : M.mem q C := by
    obtain_dep ⟨g,_,gq,_⟩ := h
    exact model.map.projection.output_mem_of_pairMember gq
  have down {n q r} (nδ : M.mem n δ) (h : Cl_const0_d δ G P n q) (rc : M.mem r C)
      (rq : Rd_entry_d r q T) : Rd_entry_d r d T := by
    have qd := (below q (range h)).mpr ⟨n,nδ,h⟩
    obtain_dep ⟨g,gg,gq,_⟩ := h
    obtain_dep ⟨t,rt⟩ := (model.map.range r).mp rc
    have ff := model.map.functions f (model.map.projection.input_mem_of_pairMember fd)
    have o i z (iz : Rd_entry_d i z f) : M.IsOrdinal z := by
      have hi := (ff.bound_l iz).1
      exact ((fn0_function_l K ff).1.2 i i z (id i hi) iz) ▸ ord.mem hi
    exact (model.relation t f r d rt fd).mpr (cl_rp_ord_trans_l Z u.base rel (model.map.functions g gg) o
      ((model.relation t g r q rt gq).mp rq) ((model.relation g f q d gq fd).mp qd))
  have fixed n : M.mem n δ → ∀ q, Cl_const0_d δ G P n q → Rd_entry_d q n e := by
    induction n using wf.induction with
    | h n ih =>
      intro nδ q const
      obtain_dep ⟨v,_,qv⟩ := iso.function.2.1 q (range const)
      have eq : v = n := Z.1.eq_of_same_members v n fun a => by
        have row := (iso.graph_l.2 q v qv).2.2 a
        refine row.trans ⟨?_,?_⟩
        · rintro ⟨r,rc,rq,ra⟩
          obtain_dep ⟨m,mδ,old⟩ := (below r rc).mp (down nδ const rc rq)
          have mn := (cl_const_mem_l Z u rel model old const).mp rq
          have ma := (fn0_function_l K iso.function).1.2 r m a (ih m mn mδ r old) ra
          exact ma ▸ mn
        · intro an
          have aδ := ord.transitive n nδ a an
          obtain_dep ⟨r,old⟩ := constants aδ
          exact ⟨r,range old,(cl_const_mem_l Z u rel model old const).mpr an,ih a an aδ r old⟩
      exact eq ▸ qv
  refine ⟨?_,fixed⟩
  obtain_dep ⟨v,_,dv⟩ := iso.function.2.1 d dc
  have eq : v = δ := Z.1.eq_of_same_members v δ fun a => by
    refine ((iso.graph_l.2 d v dv).2.2 a).trans ⟨?_,?_⟩
    · rintro ⟨q,qc,qd,qa⟩
      obtain_dep ⟨n,nδ,old⟩ := (below q qc).mp qd
      exact (fn0_function_l K iso.function).1.2 q n a (fixed n nδ q old) qa ▸ nδ
    · intro aδ
      obtain_dep ⟨q,old⟩ := constants aδ
      exact ⟨q,range old,(below q (range old)).mpr ⟨a,aδ,old⟩,fixed a aδ q old⟩
  exact eq ▸ dv

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)

/-- 原下降链的同一次同时超幂给出实际常值图、旧临界点及整个共同测度的种子判据。 -/
theorem Cl_limit_row_table_d.common_seed_l {ω Ω z δ a E F N J X U R G c P C T V e b β : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ i L A, Rd_entry_d i L J → M.mem A L → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T) (iso : Wc_iso_d C T V e)
    (crit : Cl_const0_d δ G P δ b) (be : Rd_entry_d b β e) :
    ∃ f d j, Rd_entry_d f d P ∧ (∀ i, M.mem i δ → Rd_entry_d i i f) ∧ Rd_entry_d d δ e ∧
      M.IsSetInjectionFromTo I₀ j X V ∧ (∀ x y, Rd_entry_d x y j ↔
        M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e) ∧
      Rd_entry_d δ β j ∧ M.mem δ β ∧ (∀ n, M.mem n δ → Rd_entry_d n n j) ∧
      ∀ A y, M.MemberSubset A δ → Rd_entry_d A y j → (M.mem δ y ↔ M.mem A U) := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨W,iW⟩ := (h.models.2 i).mp iw
  obtain_dep ⟨L,iL⟩ := (h.ideals.2 i).mp iw
  obtain_dep ⟨d₀,S,Q,work,_⟩ := h.theory i W L iW iL
  have into : M.MemberSubset W X := fun x hx => (h.union x).mpr ⟨i,iw,W,iW,hx⟩
  have kX := into δ work.kappa_mem
  have cover := cl_work_cover_chain_l CM hw h
  have kp := h.kp_cover_l CM hw
  have tail n (hn : M.mem n δ) := cl_work_tail_l Z₀ work into u (avoid i L · iL ·) hn
  obtain_dep ⟨f,d,_,fd,id⟩ := cl_seed_class_l Z₀ hw cover kX pool model.map
  have below q (qc : M.mem q C) := cl_seed_below_l Z₀ hw cover kp kX u sub norm tail pool rel model fd id qc
  obtain_dep ⟨de,nfix⟩ := cl_seed_collapse_l Z₀ wf kp kX work.limit.1 u rel pool model iso fd id below
  obtain_dep ⟨j,jf,read⟩ := cl_constant_map_l Z₀ kp kX u pool model.map iso
  have trace A y (hA : M.MemberSubset A δ) (ay : Rd_entry_d A y j) : M.mem δ y ↔ M.mem A U := by
    obtain_dep ⟨aX,q,cq,qy⟩ := (read A y).mp ay
    obtain ⟨dc,δV⟩ := iso.function.bound_l de
    obtain_dep ⟨qc,yV⟩ := iso.function.bound_l qy
    exact (iso.member d dc q qc δ δV y yV de qy).symm.trans
      (cl_seed_measure_l Z₀ u rel model fd id aX hA cq)
  have δβ := (read δ β).mpr ⟨kX,b,crit,be⟩
  refine_pack ⟨f,d,j,fd,id,de,jf,read,δβ,(trace δ β (fun _ h => h) δβ).mpr u.base.top,?_,trace⟩
  intro n hn
  have nX := h.transitive δ kX n hn
  obtain_dep ⟨y,_,ny⟩ := jf.1.2.2 n nX
  obtain_dep ⟨_,q,cq,qy⟩ := (read n y).mp ny
  exact (read n n).mpr ⟨nX,q,cq,nfix n hn q cq⟩

end YesMetaZFC.SetTheory.Pmax
