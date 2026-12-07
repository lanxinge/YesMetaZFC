import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawRankSource
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax
import YesMetaZFC.Model.SetTheory.Types.SubtypeUp

/-! # 原关系树的实际所属强度证书

每条活动边保留所属模型中的同一有界秩源、扩展器、不可达支撑和最大强度。
这些判断使用原关系，不把支撑对象码当成背景序数。恒等填充不添加活动证书。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate It_native_quality_d / it_native_quality_m (ω κ L F) in M using hKP, hKP.1, (kp_pair_l hKP) satisfies it_native_quality_fields_read_l :=
  ⟪∃ δ X K R, v_sigma_sat_l(δ,X) ∧ Formula.satisfies_isLimitOrdinal_iff(δ) ∧
    ep_source_sat_l(ω,κ,K,X,R) ∧ Ex_quality_fields_d(ω,κ,L,X,F)⟫

noncomputable def it_native_quality0_m : Formula 1 4 :=
  it_native_quality_m (.bound 3) (.bound 2) (.bound 1) .newest
theorem it_native_quality0_closed_l : it_native_quality0_m.FreeClosed := by
  simp -implicitDefEqProofs [it_native_quality0_m]

theorem it_native_quality_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω κ L F : Term d) :
    Formula.satisfies ρ (it_native_quality_m ω κ L F) ↔
      ∃ δ X K R, V_d (kp_pair_l hKP) δ X ∧ M.IsLimitOrdinal δ ∧
        Ep_source_d (kp_pair_l hKP) (ω.eval ρ) (κ.eval ρ) K X R ∧
        It_local_d (kp_pair_l hKP) (ω.eval ρ) X R (κ.eval ρ) (L.eval ρ) (F.eval ρ) ∧
        Sc_inaccessible_d (ω.eval ρ) X (L.eval ρ) ∧
        Ex_strength_d (kp_pair_l hKP) (ω.eval ρ) (κ.eval ρ) (L.eval ρ) X (F.eval ρ) := by
  simp only [it_native_quality_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    v_sigma_sat_l hKP,Formula.satisfies_isLimitOrdinal_iff,ep_source_sat_l hKP,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  apply exists_congr; intro δ
  apply exists_congr; intro X
  apply exists_congr; intro K
  apply exists_congr; intro R
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro source
  simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest,
    Term.eval_bound_two_push,Term.eval_bound_one_push,Term.eval_bound_zero_push] using
    ex_quality_sat_l hKP ((((ρ.push δ).push X).push K).push R)
      ω.weaken.weaken.weaken.weaken κ.weaken.weaken.weaken.weaken
      L.weaken.weaken.weaken.weaken Term.newest.weaken.weaken F.weaken.weaken.weaken.weaken
      (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using source)

noncomputable def It_owner_d (I : kpair_convention_l.Interpretation M) (Ω c κ L F : M.Domain) : Prop :=
  ∃ X R, Smdl_d I c X R ∧ ∃ w z, Rr_layer_d I Ω X R w z ∧
    Rr_truth_d I X R it_native_quality0_m (Fin.cases F (Fin.cases L (Fin.cases κ (fun _ => w))))

attribute [local simp] it_native_quality0_closed_l

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate It_owner_native_d / it_owner_m (Ω c κ L F) in M
    using I, hE, it_native_quality0_closed_l satisfies it_owner_read_l :=
  ⟪∃ X R w z, Smdl_d(c, X, R) ∧ rr_layer_sat_l(Ω, X, R, w, z) ∧
    rr_truth_sat_l(X, R, consₛ(F,consₛ(L,consₛ(κ,constₛ(1,w)))))⟫

@[simp] theorem it_owner_closed_l {d} (Ω c κ L F : Term d)
    (hΩ : Ω.freeSupport = []) (hc : c.freeSupport = []) (hκ : κ.freeSupport = [])
    (hL : L.freeSupport = []) (hF : F.freeSupport = []) : (it_owner_m Ω c κ L F).FreeClosed :=
  it_owner_m_freeClosed Ω c κ L F hΩ hc hκ hL hF

theorem it_owner_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (Ω c κ L F : Term d) :
    Formula.satisfies ρ (it_owner_m Ω c κ L F) ↔
      It_owner_d I (Ω.eval ρ) (c.eval ρ) (κ.eval ρ) (L.eval ρ) (F.eval ρ) := by
  rw [it_owner_read_l I hE]
  exact ⟨fun ⟨X, R, w, z, m, n, q⟩ => ⟨X, R, m, w, z, n, q⟩,
    fun ⟨X, R, m, w, z, n, q⟩ => ⟨X, R, w, z, m, n, q⟩⟩

variable (I : kpair_convention_l.Interpretation M)

theorem it_owner_l {Ω c X R z : M.Domain} (model : Smdl_d I c X R)
    (hN : (smdl_structure_l I (R := R) model.2.1).Models KP)
    (w κ L F δ V K S : (smdl_structure_l I (R := R) model.2.1).Domain)
    (numbers : Rr_layer_d I Ω X R w.val z)
    (rank : V_d (kp_pair_l hN) δ V)
    (height : (smdl_structure_l I (R := R) model.2.1).IsLimitOrdinal δ)
    (source : Ep_source_d (kp_pair_l hN) w κ K V S)
    (loc : It_local_d (kp_pair_l hN) w V S κ L F)
    (card : Sc_inaccessible_d w V L) (strong : Ex_strength_d (kp_pair_l hN) w κ L V F) :
    It_owner_d I Ω c κ.val L.val F.val := by
  let ρ : Env (smdl_structure_l I (R := R) model.2.1) 4 :=
    ⟨Fin.cases F (Fin.cases L (Fin.cases κ (fun _ => w))),fun _ => w⟩
  have proof : Formula.satisfies ρ it_native_quality0_m :=
    (it_native_quality_sat_l hN ρ _ _ _ _).mpr ⟨δ,V,K,S,rank,height,source,loc,card,strong⟩
  have raw := (rr_truth_native_l I model.2.1 it_native_quality0_m it_native_quality0_closed_l ρ.bound).mpr
      ((Formula.closed_env_l _ it_native_quality0_closed_l (ρ := ρ)
        (η := ⟨ρ.bound,fun _ => ρ.bound 0⟩) rfl).mp proof)
  have eq : (fun i => (ρ.bound i).val) = Fin.cases F.val (Fin.cases L.val (Fin.cases κ.val (fun _ => w.val))) := by
    funext i; exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i
  exact_pack ⟨X,R,model,w.val,z,numbers,eq ▸ raw⟩

set_predicate It_owned_d / it_owned_m (Ω Q E) in M using I :=
  ⟪∀ i p κ L F, esp_entry(i, p, E) → It_payload_d(p, κ, L, F) →
    ∃ c, esp_entry(i, c, Q) ∧ it_owner_sat_l(Ω, c, κ, L, F)⟫

theorem It_extension_d.owned_l {Ω α ξ k T Q G E β U Q' G' E' : M.Domain}
    (extension : It_extension_d α ξ k T Q G E β U Q' G' E')
    (old : It_owned_d I Ω Q E)
    (last : ∀ p κ L F, Rd_entry_d ξ p E' → It_payload_d p κ L F →
      ∃ c, Rd_entry_d ξ c Q' ∧ It_owner_d I Ω c κ L F) : It_owned_d I Ω Q' E' := by
  intro i p κ L F hp payload
  by_cases eq : i = ξ
  · exact eq ▸ last p κ L F (eq ▸ hp) payload
  · obtain_dep ⟨c,hc,quality⟩ := old i p κ L F ((extension.2.2.2.2.2 i p eq).mp hp) payload
    exact ⟨c,extension.2.2.1 i c hc,quality⟩

theorem It_extension_d.owned_pad_l {Ω α ξ k T Q G E β U Q' G' E' : M.Domain}
    (extension : It_extension_d α ξ k T Q G E β U Q' G' E')
    (old : It_owned_d I Ω Q E)
    (empty : ∀ p, Rd_entry_d ξ p E' → ∀ x, ¬ M.mem x p) : It_owned_d I Ω Q' E' :=
  extension.owned_l I old (by
    rintro p κ L F hp ⟨r,⟨a,b,_,_,pair⟩,_⟩
    exact (empty p hp a ((pair a).mpr (Or.inl rfl))).elim)

theorem It_extension_d.owned_apply_l {Ω α ξ k T Q G E β U Q' G' E' c p κ L F : M.Domain}
    (extension : It_extension_d α ξ k T Q G E β U Q' G' E')
    (old : It_owned_d I Ω Q E)
    (unique : ∀ i x y, Rd_entry_d i x E' → Rd_entry_d i y E' → x = y)
    (move : Rd_entry_d ξ p E') (payload : It_payload_d p κ L F)
    (node : Rd_entry_d ξ c Q') (quality : It_owner_d I Ω c κ L F) : It_owned_d I Ω Q' E' :=
  extension.owned_l I old (by
    intro q μ ℓ G hq pay
    have eq := unique ξ q p hq move
    subst q
    obtain ⟨rfl,rfl,rfl⟩ := payload.unique_l pay
    exact ⟨c,node,quality⟩)

end YesMetaZFC.SetTheory.LargeCardinal
