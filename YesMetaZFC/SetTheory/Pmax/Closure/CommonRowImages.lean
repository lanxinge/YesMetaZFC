import YesMetaZFC.SetTheory.Pmax.Closure.CommonConstantMap

/-! # 同一次共同坍塌中的实际载体表、理想表与精确并集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在实际共同常值图上，成员关系直接由同一个商关系与坍塌读出。 -/
theorem cl_common_member_l {δ X U R G c P C T V e j x y a b : M.Domain}
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R) (model : Rp_model_d I δ X U R c G P C T)
    (iso : Wc_iso_d C T V e)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) : M.mem x y ↔ M.mem a b := by
  obtain_dep ⟨_,q,xq,qa⟩ := (read x a).mp xa
  obtain_dep ⟨_,r,yr,rb⟩ := (read y b).mp yb
  obtain_dep ⟨qc,av⟩ := iso.function.bound_l qa
  obtain_dep ⟨rc,bv⟩ := iso.function.bound_l rb
  exact (cl_const_mem_l Z u rel model xq yr).symm.trans (iso.member q qc r rc a av b bv qa rb)

variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l K₀

/-- 用同一张共同常值图读取每行，所得后继载体正是原始行的传递像。 -/
theorem Cl_limit_row_table_d.row_image_l
    {ω Ω z δ a E F N J X U G P C T D k b B V e j i Y Y' A : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (map : Rp_map_d I₀ δ X U G P C) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (fn : M.IsSetFunctionFromTo I₀ j X V)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (iy : Rd_entry_d i Y N) (iy' : Rd_entry_d i Y' D) (ya : Rd_entry_d Y A j) :
    ∃ σ, Wc_iso_d Y' T A σ ∧ ∀ x y, Rd_entry_d x y σ ↔ M.mem x Y' ∧ Rd_entry_d x y e := by
  obtain_dep ⟨f,p,A',σ,fp,fc,pa,localIso,keep⟩ := raw.collapsed_row_l hw h iso iy iy'
  have aX := fn.input_mem_of_pairMember ya
  have ya' := (read Y A').mpr
    ⟨aX,p,⟨f,map.projection.input_mem_of_pairMember fp,fp,fun i hi => (fc i Y).mpr ⟨hi,rfl⟩⟩,pa⟩
  exact ⟨σ,fn.1.2 Y _ _ ya' ya ▸ localIso,keep⟩

/-- 同时后继的全部载体及理想以背景中的两张实际函数图收集。
    同一坍塌保持行间理想迹及上行中的计数单射，新并模型等于整个共同商的传递像。 -/
theorem Cl_limit_row_table_d.row_images_l
    {ω Ω z δ a E F N J X U R G c P C T D k b B β V e j : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I₀ δ X U R c G P C T)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (fn : M.IsSetFunctionFromTo I₀ j X V)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (κβ : Rd_entry_d δ β j) (count : M.CardinalLessOrEqual I₀ β ω) :
    ∃ N' J', M.IsSetFunctionFromTo I₀ N' ω V ∧ M.IsSetFunctionFromTo I₀ J' ω V ∧
      (∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j) ∧
      (∀ i L', Rd_entry_d i L' J' ↔ ∃ L, Rd_entry_d i L J ∧ Rd_entry_d L L' j) ∧
      (∀ x, M.mem x V ↔ ∃ i, M.mem i ω ∧ ∃ A, Rd_entry_d i A N' ∧ M.mem x A) ∧
      M.CardinalLessOrEqual I₀ V ω ∧
      ∀ i l A W L' J₀', M.mem i l → Rd_entry_d i A N' → Rd_entry_d i L' J' →
        Rd_entry_d l W N' → Rd_entry_d l J₀' J' → M.mem A W ∧ Co_ns_trace0_d L' A J₀' ∧
        ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I₀ f A β := by
  have source : M.IsSetFunctionFromTo I₀ N ω X := by
    refine ⟨h.models.1,h.models.2,fun i iw => ?_⟩
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,lY⟩ := (h.models.2 l).mp lw
    obtain ⟨J₀,lj⟩ := (h.ideals.2 l).mp lw
    exact ⟨Y,(h.union Y).mpr ⟨l,lw,W,lY,(h.link s.predecessor_mem iy il lY lj).1⟩,iy⟩
  have ideals : M.IsSetFunctionFromTo I₀ J ω X := by
    refine ⟨h.ideals.1,h.ideals.2,fun i iw => ?_⟩
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨_,_,_,src,_⟩ := h.theory i Y L iy il
    exact ⟨L,(h.union L).mpr ⟨i,iw,Y,iy,src.ideal_mem⟩,il⟩
  obtain_dep ⟨N',n',nn⟩ := ZF.exists_compositionFunction Z₀ I₀ source fn
  obtain_dep ⟨J',j',jj⟩ := ZF.exists_compositionFunction Z₀ I₀ ideals fn
  have carrier i A : Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j :=
    (nn i A).trans (and_iff_right_of_imp fun ⟨_,iy,_⟩ => source.input_mem_of_pairMember iy)
  have ideal i L : Rd_entry_d i L J' ↔ ∃ J₀, Rd_entry_d i J₀ J ∧ Rd_entry_d J₀ L j :=
    (jj i L).trans (and_iff_right_of_imp fun ⟨_,iy,_⟩ => ideals.input_mem_of_pairMember iy)
  have row {i A} (ia : Rd_entry_d i A N') :
      ∃ Y Y' σ, Rd_entry_d i Y N ∧ Rd_entry_d i Y' D ∧ Wc_iso_d Y' T A σ ∧
        ∀ x y, Rd_entry_d x y σ ↔ M.mem x Y' ∧ Rd_entry_d x y e := by
    obtain_dep ⟨Y,iy,ya⟩ := (carrier i A).mp ia
    obtain_dep ⟨Y',iy'⟩ := (raw.function.2 i).mp (source.input_mem_of_pairMember iy)
    obtain_dep ⟨σ,localIso,compare⟩ := h.row_image_l CM hw model.map raw iso fn read iy iy' ya
    exact_pack ⟨Y,Y',σ,iy,iy',localIso,compare⟩
  have union x : M.mem x V ↔ ∃ i, M.mem i ω ∧ ∃ A, Rd_entry_d i A N' ∧ M.mem x A := by
    constructor
    · intro xv
      obtain_dep ⟨q,qc,qx⟩ := iso.onto x xv
      obtain_dep ⟨i,Y,Y',iy,iy',one⟩ := raw.finite_cover_l CM hw h pool model.map [q] (by simpa using qc)
      have iw := source.input_mem_of_pairMember iy
      obtain_dep ⟨A,_,ia⟩ := n'.2.2 i iw
      obtain_dep ⟨W,W',σ,_,iw',localIso,compare⟩ := row ia
      have eq := raw.function.1.2 i Y' W' iy' iw'
      exact ⟨i,iw,A,ia,(localIso.function.bound_l ((compare q x).mpr ⟨eq ▸ one q (by simp),qx⟩)).2⟩
    · rintro ⟨i,_,A,ia,xa⟩
      obtain_dep ⟨_,_,_,_,_,localIso,compare⟩ := row ia
      obtain_dep ⟨q,_,qx⟩ := localIso.onto x xa
      exact (iso.function.bound_l ((compare q x).mp qx).2).2
  have links i l A W S T (il : M.mem i l) (ia : Rd_entry_d i A N') (is : Rd_entry_d i S J')
      (lw : Rd_entry_d l W N') (lt : Rd_entry_d l T J') :
      M.mem A W ∧ Co_ns_trace0_d S A T ∧ ∃ f, M.mem f W ∧ M.IsSetInjectionFromTo I₀ f A β := by
    obtain_dep ⟨Y,iy,ya⟩ := (carrier i A).mp ia
    obtain_dep ⟨Y₀,lY,yw⟩ := (carrier l W).mp lw
    obtain_dep ⟨L,iL,ls⟩ := (ideal i S).mp is
    obtain_dep ⟨L₀,lL,lj⟩ := (ideal l T).mp lt
    obtain_dep ⟨yY₀,trace,⟨m,mY₀,inj⟩,_⟩ := h.link il iy iL lY lL
    have lm {x y a b} (xa : Rd_entry_d x a j) (yb : Rd_entry_d y b j) :=
      cl_common_member_l Z₀ u rel model iso read xa yb
    have aW := (lm ya yw).mp yY₀
    have truth := h.common_delta_l CM hw u rel pool model raw iso read (n := 3)
    let ρ : Env M 3 := ⟨fun i => [L,Y,L₀].get i,fun _ => Y⟩
    let η : Env M 3 := ⟨fun i => [S,A,T].get i,fun _ => A⟩
    let φ := co_ns_trace0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    have moved := (co_ns_trace0_sat_l η ..).mp
      ((truth φ (co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl) (co_ns_trace0_delta_l ..) ρ η
        (Fin.cases ls (Fin.cases ya (Fin.cases lj (fun i => i.elim0))))).mp
        ((co_ns_trace0_sat_l ρ ..).mpr trace))
    obtain_dep ⟨f,_,mf⟩ := fn.2.2 m (h.transitive Y₀ (source.output_mem_of_pairMember lY) m mY₀)
    let ρ₀ : Env M 3 := ⟨fun i => [Y,δ,m].get i,fun _ => Y⟩
    let η₀ : Env M 3 := ⟨fun i => [A,β,f].get i,fun _ => A⟩
    let ψ := co_inj0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    have nf := (co_inj0_iff_l K₀).mp ((co_inj0_sat_l Z₀.1 η₀ ..).mp
      ((truth ψ (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) ρ₀ η₀
        (Fin.cases ya (Fin.cases κβ (Fin.cases mf (fun i => i.elim0))))).mp
        ((co_inj0_sat_l Z₀.1 ρ₀ ..).mpr ((co_inj0_iff_l K₀).mpr inj))))
    exact ⟨aW,moved,f,(lm mf yw).mp mY₀,nf⟩
  have size i A (ia : Rd_entry_d i A N') : M.CardinalLessOrEqual I₀ A ω := by
    have iw := n'.input_mem_of_pairMember ia
    obtain_dep ⟨l,s,lw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,_,lY⟩ := n'.2.2 l lw
    obtain_dep ⟨L,_,iL⟩ := j'.2.2 i iw
    obtain_dep ⟨L₀,_,lL⟩ := j'.2.2 l lw
    obtain_dep ⟨_,_,f,_,ff⟩ := links i l A W L L₀ s.predecessor_mem ia iL lY lL
    obtain_dep ⟨q,iq⟩ := count
    exact ZF.exists_compositionInjection Z₀ I₀ ff iq
  obtain_dep ⟨Q,range⟩ := rd_fun_exists_l K₀ .range N' N' N'
  have nQ : M.IsSetFunctionFromTo I₀ N' ω Q := ⟨n'.1,n'.2.1,fun i iw => by
    obtain_dep ⟨A,_,ia⟩ := n'.2.2 i iw
    exact ⟨A,(range A).mpr ⟨i,ia⟩,ia⟩⟩
  have union' x : M.mem x V ↔ ∃ i A, Rd_entry_d i A N' ∧ M.mem x A :=
    (union x).trans ⟨fun ⟨i,_,A,ia,xa⟩ => ⟨i,A,ia,xa⟩,
      fun ⟨i,A,ia,xa⟩ => ⟨i,n'.input_mem_of_pairMember ia,A,ia,xa⟩⟩
  exact_pack ⟨N',J',n',j',carrier,ideal,union,
    ZFC.cc_union_countable_l I₀ CM hw nQ union' (fun A aq => by
      obtain_dep ⟨i,ia⟩ := (range A).mp aq
      exact size i A ia),links⟩

end YesMetaZFC.SetTheory.Pmax
