import YesMetaZFC.SetTheory.Pmax.Closure.CommonOldCoordinates
import YesMetaZFC.SetTheory.Pmax.Closure.CommonRowImages

/-! # 共同后继在较晚行内保存实际历史档案及原根的 HC 证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 给定两张后继行的精确常值像，较晚行含有较早行的实际搬运档案，
    并仍有原根条件的可数传递覆盖及计数图。 -/
theorem Cl_limit_row_table_d.next_archive_l
    {ω Ω z δ a E F N J X U R G c P C T V e j D k b B β a' i l Y W L J₀ A W' L' : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (ef : M.IsSetFunction I E) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (sub : M.MemberSubset U X) (norm : Cl_normal_d X δ U)
    (avoid : ∀ A, M.mem A J₀ → ¬ M.mem A U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T) (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (iso : Wc_iso_d C T V e) (fn : M.IsSetFunctionFromTo I j X V)
    (read : ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ q, Cl_const0_d δ G P x q ∧ Rd_entry_d q y e)
    (δβ : M.mem δ β) (jδ : Rd_entry_d δ β j) (fix : ∀ t, M.mem t δ → Rd_entry_d t t j)
    (aa : Rd_entry_d a a' j)
    (il : M.mem i l) (iy : Rd_entry_d i Y N) (iL : Rd_entry_d i L J)
    (lw : Rd_entry_d l W N) (lJ : Rd_entry_d l J₀ J)
    (yA : Rd_entry_d Y A j) (ll : Rd_entry_d L L' j) (ww : Rd_entry_d W W' j) :
    ∃ p r', ∃ _root : Co_pmax_condition_d Z ω Ω z p, ∃ w : Fin 19 → M.Domain,
      Rd_entry_d i p E ∧ Kh_counted_in_d W' ω p ∧ M.mem r' W' ∧
      Rt_tuple_d w r' ∧ Cl_limit_record_d ω z β a' p w ∧ w 12 = A ∧ w 15 = L' ∧
      (∃ f, (∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) ∧
        ∀ c R d S, Smem_d I c Y R → Smem_d I d A S → Smap_d I ω c d Y A f) ∧
      ∃ r v, M.mem r W ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧ Rd_entry_d r r' j := by
  obtain_dep ⟨p,r,root,v,w,g,ip,rW,code,old,vy,vl,img,wβ,new,hist,same,edge,values⟩ :=
    h.archive_tail_l CM wf hw zero ef u sub norm avoid rel pool model raw iso fn read
      δβ jδ fix il iy iL lw lJ
  obtain_dep ⟨d,S,Q,work,sep,ωW,nw,height⟩ := h.theory l W J₀ lw lJ
  have lω := (h.models.2 l).mpr ⟨W,lw⟩
  have into : M.MemberSubset W X := fun x hx => (h.union x).mpr ⟨l,lω,W,lw,hx⟩
  have wa : w 17 = a' := fn.1.2 a _ _ (old.2.2.2.1 ▸ img 17) aa
  have wy : w 12 = A := fn.1.2 Y _ _ (vy ▸ img 12) yA
  have wL : w 15 = L' := fn.1.2 L _ _ (vl ▸ img 15) ll
  have member {x y X' Y' : M.Domain} (xy : Rd_entry_d x X' j) (yz : Rd_entry_d y Y' j) :=
    cl_common_member_l Z u rel model iso read xy yz
  obtain_dep ⟨r',_,rr⟩ := fn.2.2 r (into r rW)
  let ρ : Env M 20 := ⟨Fin.cases r v,fun _ => r⟩
  let η : Env M 20 := ⟨Fin.cases r' w,fun _ => r'⟩
  let t : Fin 19 → Term 20 := fun i => .bound i.succ
  have code' : Rt_tuple_d w r' := (rt_tuple0_sat_l Z.1 η t .newest).mp
    ((h.common_delta_l CM hw u rel pool model raw iso read (rt_tuple0_m t .newest)
      (rt_tuple0_closed_l _ _ (fun _ => rfl) rfl) (rt_tuple0_delta_l ..)
      ρ η (Fin.cases rr img)).mp ((rt_tuple0_sat_l Z.1 ρ t .newest).mpr code))
  obtain_dep ⟨_,_,_,p₀,_,_,ip₀,hc,_,_,_,_,_⟩ := h.link il iy iL lw lJ
  have pp := ef.2 i p₀ p ip₀ ip
  subst p₀
  obtain_dep ⟨H,hW,f,fW,cover⟩ := hc
  obtain ⟨ωδ,tail⟩ := cl_work_omega_tail_l Z hw work ωW nw height into u avoid
  have ff := fn0_function_l K cover.2.2.1
  have count : M.IsSetInjectionFromTo I f H ω :=
    ⟨ff,fun x y n xn yn => cover.2.2.2 x (ff.input_mem_of_pairMember xn)
      y (ff.input_mem_of_pairMember yn) n (ff.output_mem_of_pairMember xn) xn yn⟩
  obtain_dep ⟨hh,hfix⟩ := cl_common_counted_fixed_l Z hw (cl_work_cover_chain_l CM hw h) (h.kp_cover_l CM hw)
    u sub norm tail work.limit.1 ωδ (into δ work.kappa_mem) (into H hW) (into f fW) count cover.1
    rel pool model iso read
  obtain_dep ⟨f',_,fimg⟩ := fn.2.2 f (into f fW)
  let ρ₀ : Env M 4 := ⟨fun i => [ω,H,f,p].get i,fun _ => H⟩
  let η₀ : Env M 4 := ⟨fun i => [ω,H,f',p].get i,fun _ => H⟩
  let φ := kc_cover_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have hc' : Kc_cover_d ω H f' p := (kc_cover_sat_l Z.1 η₀ ..).mp
    ((h.common_delta_l CM hw u rel pool model raw iso read φ
      (kc_cover_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (kc_cover_delta_l ..) ρ₀ η₀
      (Fin.cases (fix ω ωδ) (Fin.cases hh (Fin.cases fimg (Fin.cases (hfix p cover.2.1) (fun i => i.elim0)))))).mp
      ((kc_cover_sat_l Z.1 ρ₀ ..).mpr cover))
  have tailMap : ∀ c R d S, Smem_d I c Y R → Smem_d I d A S → Smap_d I ω c d Y A g := by
    intro c R d S src dst
    obtain_dep ⟨_,basis⟩ := root.row_l Z wf hw
    obtain_dep ⟨_,_,tip₀,_,mem₀,_,_,_,_,_⟩ := cl_limit_record_read_l Z hw root basis old
    have tip := ((same δ (.inl rfl)).model (v 11)).mp tip₀
    have tip' : Rd_entry_d β (w 11) (w 3) := wβ ▸ new.1.2.2.2.1
    obtain ⟨_,mem₁⟩ := (co_member0_iff_l K).mp new.1.2.2.2.2.1
    have exactMap := hist.diagram.elementary δ β g (v 11) (v 12) (v 13) (w 11) (w 12) (w 13)
      edge tip tip' mem₀.1 mem₁.1
    subst Y A
    obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 src mem₀
    obtain ⟨rfl,rfl⟩ := smem_unique_l I Z.1 dst mem₁
    exact exactMap
  exact_pack ⟨p,r',root,w,ip,⟨H,(member hh ww).mp hW,f',(member fimg ww).mp fW,hc'⟩,
    (member rr ww).mp rW,code',wa ▸ new,wy,wL,⟨g,fun x y => vy ▸ values x y,tailMap⟩,r,v,rW,code,old,rr⟩

end YesMetaZFC.SetTheory.Pmax
