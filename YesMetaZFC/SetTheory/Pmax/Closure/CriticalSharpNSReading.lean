import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSCollapse
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpSuccessorFunction

/-! # 在同一个原始商中读出两种后继函数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 同一个正规泛型中，后继函数代表读作常值俱乐部上恒等类的下一点。
    规范函数代表的全部成员则与原 γ 严格保序地对应。 -/
theorem cl_ns_raw_functions_l {ω Ω C γ π J Q R : M.Domain} {U : M.Domain → Prop}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (reg : M.IsRegularCardinal I Ω) (wΩ : M.mem ω Ω)
    (club : Oc_club_d Ω C) (oγ : M.IsOrdinal γ) (p : M.IsSetBijectionFromTo I π Ω γ)
    (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q R Q U) :
    ∃ hU : Nu_filter_d Ω U,
      let N := nu_pred_structure_l I hU Z
      ∃ s f g : Nu_rep_m I Ω,
        N.Models ZFC ∧ (∀ i, M.mem i Ω → Rd_entry_d i i s.graph) ∧
        (∀ i a, Rd_entry_d i a f.graph ↔ M.mem i Ω ∧ Cl_ind_next_d C i a) ∧
        (∀ i a, Rd_entry_d i a g.graph ↔ M.mem i Ω ∧ Cl_otp_d i γ π a) ∧
        (∃ c : N.Domain, Nu_pred_image_d I hU C c ∧
          Cl_ind_next_d c (nu_pred_class_l I hU s) (nu_pred_class_l I hU f)) ∧
        N.IsOrdinal (nu_pred_class_l I hU s) ∧
        (∀ q, N.mem q (nu_pred_class_l I hU s) ↔ ∃ x, M.mem x Ω ∧ Nu_pred_image_d I hU x q) ∧
        (∀ A, M.MemberSubset A Ω → ∃ t : N.Domain,
          ∀ q, N.mem q t ↔ ∃ a, M.mem a A ∧ Nu_pred_image_d I hU a q) ∧
        N.IsOrdinal (nu_pred_class_l I hU f) ∧
        (N.IsOrdinal (nu_pred_class_l I hU g)) ∧
        ∃ H : M.Domain → N.Domain → Prop,
          (∀ x, M.mem x γ → ∃ q, N.mem q (nu_pred_class_l I hU g) ∧ H x q) ∧
          (∀ q, N.mem q (nu_pred_class_l I hU g) ↔ ∃ x, M.mem x γ ∧ H x q) ∧
          ∀ x y q r, H x q → H y r → (N.mem q r ↔ M.mem x y) := by
  obtain ⟨hU,model,s,diag,below,subsets⟩ := cl_ns_raw_subsets_l CM hw wΩ reg ns pos order gen
  let N := nu_pred_structure_l I hU Z
  let nk := ZF.modelsKP (ZFC.models_zf_l model)
  obtain ⟨f,ff,fs⟩ := cl_ind_next_graph_l Z hΩ.1 club
  obtain ⟨g,gf,gs⟩ := cl_ns_canonical_graph_l CM hw hΩ oγ p.1.1.1
  let F := fn0_function_l K ff
  let G := fn0_function_l K gf
  let fr : Nu_rep_m I Ω := ⟨f,F.1,F.2.1⟩
  let gr : Nu_rep_m I Ω := ⟨g,G.1,G.2.1⟩
  have ordinalClass (r : Nu_rep_m I Ω) (hr : ∀ i, M.mem i Ω → ∃ x, M.IsOrdinal x ∧ Rd_entry_d i x r.graph) :
      N.IsOrdinal (nu_pred_class_l I hU r) := by
    let ρ : Env N 1 := ⟨fun _ => nu_pred_class_l I hU r,fun _ => nu_pred_class_l I hU r⟩
    apply (KP.ord0_sat_l nk ρ .newest).mp
    apply (nu_pred_project_l hU CM (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) (fun _ => r) ρ (fun _ => rfl) Ω).mpr
    refine ⟨Ω,hU.top,fun i hi => ?_⟩
    obtain ⟨x,ox,ix⟩ := hr i hi
    exact ⟨fun _ => x,fun _ => ix,(KP.ord0_sat_l K (⟨fun _ => x,fun _ => Ω⟩ : Env M 1) .newest).mpr ox⟩
  refine ⟨hU,s,fr,gr,model,diag,fs,gs,?_,ordinalClass s (fun i hi => ⟨i,hΩ.1.mem hi,diag i hi⟩),below,?_,?_,?_⟩
  · obtain ⟨c,hc⟩ := nu_const_exists_l I Z (κ := Ω) C
    let r : Fin 3 → Nu_rep_m I Ω := Fin.cases c (Fin.cases s fun _ => fr)
    let ρ : Env N 3 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU c⟩
    let φ : Formula 1 3 := cl_ind_next_m (.bound 0) (.bound 1) (.bound 2)
    have fc : φ.FreeClosed := cl_ind_next_m_freeClosed _ _ _ rfl rfl rfl
    have sat := (nu_pred_project_l hU CM φ fc r ρ (fun _ => rfl) Ω).mpr (by
      refine ⟨Ω,hU.top,?_⟩
      intro i hi
      obtain ⟨b,_,ib⟩ := ff.2.1 i hi
      let v : Fin 3 → M.Domain := Fin.cases C (Fin.cases i fun _ => b)
      exact ⟨v,Fin.cases (hc i hi) (Fin.cases (diag i hi) fun _ => ib),
        (cl_ind_next_sat_l (⟨v,fun _ => Ω⟩ : Env M 3) ..).mpr ((fs i b).mp ib).2⟩)
    exact ⟨nu_pred_class_l I hU c,⟨c,hc,rfl⟩,(cl_ind_next_sat_l ρ ..).mp sat⟩
  · intro A sub
    obtain ⟨_,t,_,_,read⟩ := subsets A sub
    exact ⟨t,read⟩
  · apply ordinalClass fr
    intro i hi
    obtain ⟨x,hx,ix⟩ := ff.2.1 i hi
    exact ⟨x,hΩ.1.mem hx,ix⟩
  · obtain ⟨u,hu⟩ := nu_const_exists_l I Z (κ := Ω) γ
    obtain ⟨v,hv⟩ := nu_const_exists_l I Z (κ := Ω) π
    let r : Fin 4 → Nu_rep_m I Ω := Fin.cases s (Fin.cases u (Fin.cases v fun _ => gr))
    let ρ : Env N 4 := ⟨fun i => nu_pred_class_l I hU (r i),fun _ => nu_pred_class_l I hU u⟩
    let φ : Formula 1 4 := cl_otp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    have fc : φ.FreeClosed := cl_otp_m_freeClosed _ _ _ _ rfl rfl rfl rfl
    have sat := (nu_pred_project_l hU CM φ fc r ρ (fun _ => rfl) Ω).mpr (by
      refine ⟨Ω,hU.top,?_⟩
      intro i hi
      obtain ⟨b,_,ib⟩ := gf.2.1 i hi
      let a : Fin 4 → M.Domain := Fin.cases i (Fin.cases γ (Fin.cases π fun _ => b))
      exact ⟨a,Fin.cases (diag i hi) (Fin.cases (hu i hi) (Fin.cases (hv i hi) fun _ => ib)),
        (cl_otp_sat_l K (⟨a,fun _ => Ω⟩ : Env M 4) ..).mpr ((gs i b).mp ib).2⟩)
    obtain ⟨A,R,F,slice⟩ := (cl_otp_sat_l nk ρ ..).mp sat
    let T : N.Domain := nu_pred_class_l I hU gr
    let qπ : N.Domain := nu_pred_class_l I hU v
    let qγ : N.Domain := nu_pred_class_l I hU u
    have iπ : Nu_pred_image_d I hU π qπ := ⟨v,hv,rfl⟩
    have iγ : Nu_pred_image_d I hU γ qγ := ⟨u,hu,rfl⟩
    let σ : Env M 1 := ⟨fun _ => γ,fun _ => γ⟩
    let τ : Env N 1 := ⟨fun _ => qγ,fun _ => qγ⟩
    have oqγ := (KP.ord0_sat_l nk τ .newest).mp ((nu_pred_elementary_l hU CM (KP.ord0_m .newest)
      (KP.ord0_m_freeClosed _ rfl) σ τ (fun _ => iγ)).mpr ((KP.ord0_sat_l K σ .newest).mpr oγ))
    obtain ⟨qΩ,iΩ⟩ := nu_pred_image_total_l I hU Z Ω
    have inj := nu_pred_injection_l hU CM iΩ iγ iπ p.1
    have source (q : N.Domain) : N.mem q A ↔ ∃ x, M.mem x γ ∧ Nu_pred_image_d I hU x q := by
      constructor
      · intro qa
        obtain ⟨_,i,id,iq⟩ := slice.carrier_l.mp qa
        obtain ⟨a,aΩ,ia⟩ := (below i).mp id
        obtain ⟨x,xγ,ax⟩ := p.1.1.2.2 a aΩ
        obtain ⟨z,xz⟩ := nu_pred_image_total_l I hU Z x
        have iz := (nu_pred_entry_l hU CM ia xz iπ).mpr ax
        exact ⟨x,xγ,(inj.1.1.2 i q z iq iz).symm ▸ xz⟩
      · rintro ⟨x,xγ,xq⟩
        obtain ⟨a,aΩ,ax⟩ := p.2 x xγ
        obtain ⟨i,ai⟩ := nu_pred_image_total_l I hU Z a
        exact slice.carrier_l.mpr ⟨(nu_pred_image_member_l I hU xq iγ).mpr xγ,i,
          (below i).mpr ⟨a,aΩ,ai⟩,(nu_pred_entry_l hU CM ai xq iπ).mpr ax⟩
    let H (x : M.Domain) (y : N.Domain) := ∃ a, N.mem a A ∧ Nu_pred_image_d I hU x a ∧ Rd_entry_d a y F
    let iso := slice.2.2.2
    refine ⟨cl_slice_ordinal_l nk oqγ slice,H,?_,?_,?_⟩
    · intro x xγ
      obtain ⟨a,xa⟩ := nu_pred_image_total_l I hU Z x
      have aA := (source a).mpr ⟨x,xγ,xa⟩
      obtain ⟨y,yT,ay⟩ := iso.function.2.1 a aA
      exact ⟨y,yT,a,aA,xa,ay⟩
    · intro y
      constructor
      · intro yT
        obtain ⟨a,aA,ay⟩ := iso.onto y yT
        obtain ⟨x,xγ,xa⟩ := (source a).mp aA
        exact ⟨x,xγ,a,aA,xa,ay⟩
      · rintro ⟨x,_,a,_,_,ay⟩
        exact (iso.function.bound_l ay).2
    · rintro x y q r ⟨a,aA,xa,aq⟩ ⟨b,bA,yb,br⟩
      exact (iso.member a aA b bA q (iso.function.bound_l aq).2 r (iso.function.bound_l br).2 aq br).symm.trans
        ((cl_mem_graph_l nk slice.2.2.1).trans
          ((and_iff_right aA).trans ((and_iff_right bA).trans (nu_pred_image_member_l I hU xa yb))))

end YesMetaZFC.SetTheory.Pmax
