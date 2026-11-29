import YesMetaZFC.SetTheory.Pmax.Condition.HistorySuccessor

/-! # 普通可迭代性兑现带种子的同一个实际后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 普通可迭代性量化带原滤子表和原极限覆盖的实际历史，允许 Ω 末端。 -/
def Co_iterable_d (ω Ω z c₀ κ₀ J₀ : M.Domain) : Prop :=
  ∀ α T Q G H, (∀ i, M.mem i α → i = Ω ∨ M.mem i Ω) →
    It_diagram_d I ω α T Q G → (∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) →
    Rd_entry_d z c₀ Q → Il_input_successors_d Z ω α Q G z κ₀ J₀ H → Il_input_limits_d Z α Q G →
    ∀ i b B S, Rd_entry_d i b Q → ∀ dst : Smdl_d I b B S,
      WellFounded (smdl_structure_l I (R := S) dst.2.1).mem

theorem co_internal_wf_l {b B S : M.Domain} (dst : Smdl_d I b B S)
    (wf : WellFounded (smdl_structure_l I (R := S) dst.2.1).mem) : Wf_rel_d B S := by
  classical
  intro A sub ne
  obtain ⟨x,xA⟩ := ne
  let N := smdl_structure_l I (R := S) dst.2.1
  have minimum (x : N.Domain) :
      M.mem x.val A → ∃ y, M.mem y A ∧ ∀ t, M.mem t A → ¬ Rd_entry_d t y S := by
    induction x using wf.induction with
    | h x ih =>
      intro xA
      by_cases h : ∃ t, M.mem t A ∧ Rd_entry_d t x.val S
      · obtain ⟨t,tA,tx⟩ := h
        exact ih ⟨t,sub t tA⟩ tx tA
      · exact ⟨x.val,xA,fun t tA tx => h ⟨t,tA,tx⟩⟩
  exact minimum ⟨x,sub x xA⟩ xA

/-- 用原始后继延长见证触发普通可迭代性，再用同一滤子和坍塌箭头产生传递前缀。 -/
theorem co_history_seed_successor_l
    {ω Ω α ξ T Q G z c₀ κ₀ J₀ H p κ J D c R P A : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (oΩ : M.IsOrdinal Ω) (αΩ : M.mem α Ω)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀)
    (hα : M.SuccessorOf α ξ) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i k, M.mem k α → M.mem i k → Rd_entry_d i k T)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (limits : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c₀ Q) (zp : It_map_d G z ξ p) (kκ : Rd_entry_d κ₀ κ p) (jJ : Rd_entry_d J₀ J p)
    (xc : Rd_entry_d ξ c Q) (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (kD : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (count : M.CardinalLessOrEqual I D ω) (κD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D)
    (lim : M.IsLimitOrdinal κ) (bound : Id_bounded_d κ J)
    (th : Sc_theory_d I ω D R) (unif : Sc_uniform_d I ω D R κ)
    (power : FilterZF.Source_d D κ P)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (normal : Id_normal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨κ,κD⟩ ⟨J,jD⟩)
    (ap : M.mem A P) (aj : ¬ M.mem A J) :
    ∃ β T' Q' G' H' U Y a S j κ', M.SuccessorOf β α ∧ It_diagram_d I ω β T' Q' G' ∧
      (∀ i k, M.mem k β → M.mem i k → Rd_entry_d i k T') ∧
      Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = a)) ∧
      (∀ i k f, M.mem k α → (It_map_d G' i k f ↔ It_map_d G i k f)) ∧
      (∀ i u, Rd_entry_d i u H' ↔ (M.mem i α ∧ Rd_entry_d i u H) ∨ (i = α ∧ u = U)) ∧
      Rd_entry_d α a Q' ∧ It_map_d G' ξ α j ∧ M.mem A U ∧
      M.TransitiveSet Y ∧ Smem_d I a Y S ∧ M.CardinalLessOrEqual I Y ω ∧
      Rd_entry_d κ κ' j ∧ M.mem κ κ' ∧ (∀ x, M.mem x κ → Rd_entry_d x x j) ∧
      ∀ B y, M.mem B P → Rd_entry_d B y j → (M.mem κ y ↔ M.mem B U) := by
  obtain ⟨q,U,t,o,F,π,B,S,j,d,aU,bcount,raw,archive,succ,coord⟩ :=
    co_seed_raw_successor_l Z hw dc tr src kD count κD pD jD lim bound th unif power ideal normal ap aj
  obtain ⟨γ,T₀,Q₀,G₀,H₀,hγ,orig,lin,st,lm,qr,_,_,ao,_⟩ :=
    co_history_add_successor_l Z hw hα diag linear steps limits zp kκ jJ xc src.1 succ
  have bounded i (iγ : M.mem i γ) : i = Ω ∨ M.mem i Ω := .inr
    (((hγ i).mp iγ).elim (oΩ.transitive α αΩ i) (fun eq => (Z.1.eq_of_same_members i α eq).symm ▸ αΩ))
  have wf := iterable γ T₀ Q₀ G₀ H₀ bounded orig lin ((qr z c₀).mpr (.inl zc)) st lm α o B S ao
    (succ.arrow_l Z).1
  obtain ⟨Y,a,S₁,j₁,κ',trY,sy,cy,mj,step,kj,klt,fix,read⟩ :=
    co_seed_collapse_l Z hw tr src κD lim.1 bcount raw archive coord (co_internal_wf_l Z (succ.arrow_l Z).1 wf)
  obtain ⟨β,T',Q',G',H',hβ,out,ln,st',lm',qr',gr',hr',aq,jg⟩ :=
    co_history_add_successor_l Z hw hα diag linear steps limits zp kκ jJ xc src.1 step
  exact ⟨β,T',Q',G',H',U,Y,a,S₁,j₁,κ',hβ,out,ln,st',lm',qr',gr',hr',aq,jg,aU,trY,sy,cy,kj,klt,fix,read⟩

end YesMetaZFC.SetTheory.Pmax
