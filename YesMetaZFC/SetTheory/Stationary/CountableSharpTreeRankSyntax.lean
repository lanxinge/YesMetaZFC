import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRank

/-! # 每个正条件的覆盖公式及其传递源检验 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

attribute [local simp] cr_tree_total_m_freeClosed in
set_predicate Cr_force_cover_fields_d / cr_force_cover_fields_m (P Q w Y F T S) in M using
    cr_tree_total_m, cr_tree_total_m_freeClosed satisfies cr_force_cover_read_l :=
  ⟪∀ b ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(b,P) → (∃ τ:5,
    check_sat_l(b,w,τ[0]) ∧ check_sat_l(b,Y,τ[1]) ∧ check_sat_l(b,F,τ[2]) ∧
    check_sat_l(b,T,τ[3]) ∧ check_sat_l(b,S,τ[4]) ∧
      force_at_anchor_sat_l(τ,P,Q,P,b,b))⟫

theorem cr_force_cover_sat_l (hE : Extensional M) {n} (ρ : Env M n) (P Q w Y F T S : Term n) :
    Formula.satisfies ρ (cr_force_cover_fields_m P Q w Y F T S) ↔
      Cr_force_cover_d (P.eval ρ) (Q.eval ρ) (w.eval ρ) (Y.eval ρ) (F.eval ρ) (T.eval ρ) (S.eval ρ) := by
  rw [cr_force_cover_read_l hE,Cr_force_cover_fields_d,Cr_force_cover_d]
  constructor
  · intro h b hb ne
    obtain ⟨τ,h0,h1,h2,h3,h4,force⟩ := h b hb ne
    exact ⟨τ,fun i => Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3
      (Fin.cases h4 (fun k => Fin.elim0 k))))) i,force⟩
  · intro h b hb ne
    obtain ⟨τ,check,force⟩ := h b hb ne
    exact ⟨τ,check 0,check 1,check 2,check 3,check 4,force⟩

def cr_force_cover_m : Formula 1 7 :=
  cr_force_cover_fields_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem cr_force_cover_closed_l : cr_force_cover_m.FreeClosed :=
  cr_force_cover_fields_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

/-! ## 可数反射保留指定传递源中的原力迫覆盖 -/

section
variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Cr_rank_cover_input_d / cr_rank_cover_input_m (a:11) bound in M using Z, Z.1, I :=
  ⟪Smem_d(a[1] ,a[0] ,a[2]) ∧ Formula.satisfies_isTransitive_iff(a[0]) ∧
    Formula.satisfies_isOmega_iff(a[3]) ∧ zc_model_sat_l(a[3] ,a[1] ,a[0] ,a[2]) ∧
    a[3] ∈ a[0] ∧ a[4] ∈ a[0] ∧ a[5] ∈ a[0] ∧ a[6] ∈ a[0] ∧ a[7] ∈ a[0] ∧ a[8] ∈ a[0] ∧ a[9] ∈ a[0] ∧ a[10] ∈ a[0] ∧
    Formula.satisfies_isCartesianProduct_iff(a[7] ,a[3] ,a[6]) ∧ fseq_space_sat_l(a[3] ,a[7] ,a[8]) ∧
    tree_sat_l(a[8] ,a[9]) ∧ tree_sat_l(a[8] ,a[10]) ∧ cond_order_sat_l(a[4] ,a[5] ,a[4]) ∧
    cr_force_cover_sat_l(a[4] ,a[5] ,a[3] ,a[7] ,a[8] ,a[9] ,a[10])⟫

private def cr_rank_cover_args_l : Fin 7 → Fin 11 := fun i => [4,5,3,7,8,9,10].get i

private def cr_rank_cover_m : Formula 1 11 :=
  lr_rel_m cr_force_cover_m (.bound 0) (fun i => .bound (cr_rank_cover_args_l i))

private theorem cr_rank_cover_closed_l : cr_rank_cover_m.FreeClosed :=
  lr_rel_closed_l _ cr_force_cover_closed_l _ _ rfl fun _ => rfl

private theorem cr_rank_cover_sat_l (ρ : Env M 11)
    (src : Smem_d I (ρ.bound 1) (ρ.bound 0) (ρ.bound 2)) (tr : M.TransitiveSet (ρ.bound 0))
    (a : Fin 7 → (smdl_structure_l I (R := ρ.bound 2) src.1.2.1).Domain)
    (eq : ∀ i, (a i).val = ρ.bound (cr_rank_cover_args_l i))
    (ZN : (smdl_structure_l I (R := ρ.bound 2) src.1.2.1).Models ZF) :
    Formula.satisfies ρ cr_rank_cover_m ↔ Cr_force_cover_d (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) := by
  let N := smdl_structure_l I (R := ρ.bound 2) src.1.2.1
  let η : Env N 7 := ⟨a,fun _ => a 0⟩
  exact (lr_rel_decode_l I src.1 src.2 tr cr_force_cover_m cr_force_cover_closed_l η ρ (.bound 0)
    (fun i => .bound (cr_rank_cover_args_l i)) rfl (fun i => (eq i).symm)).trans
      (cr_force_cover_sat_l ZN.1 η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6))

end

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两棵低秩树的覆盖由实际外部 ZFC 背景下传到含它们的传递 ZFC 源。
    外部可达性只涉及该源，反射后仍沿子结构成员关系保持。 -/
theorem Cr_force_cover_d.pull_l {X c R : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (acc : Acc M.mem X)
    (w P Q H Y F T S : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (hw : M.IsOmega w.val) (cert : Zc_model_d I w.val c X R)
    (pair : M.IsCartesianProduct I Y.val w.val H.val) (space : Fseq_space_d I w.val Y.val F.val)
    (pos : Tree_d F.val T.val) (neg : Tree_d F.val S.val)
    (O : Cond_order_d M P.val Q.val P.val)
    (cover : Cr_force_cover_d P.val Q.val w.val Y.val F.val T.val S.val) :
    Cr_force_cover_d P Q w Y F T S := by
  let ρ : Env M 11 := ⟨fun i => [X,c,R,w.val,P.val,Q.val,H.val,Y.val,F.val,T.val,S.val].get i,fun _ => X⟩
  have sat : Formula.satisfies ρ cr_rank_cover_input_m := (cr_rank_cover_input_sat_l Z ρ).mpr
    ⟨src,tr,hw,cert,w.property,P.property,Q.property,H.property,Y.property,F.property,T.property,S.property,
      pair,space,pos,neg,O,cover⟩
  obtain ⟨A,elem,params,ext,e,onto⟩ := FirstOrderSemantics.countable_parameters_l M Z.1 ρ.bound
  let B := FirstOrderSemantics.reduct A.structure_m
  let CB := (FirstOrderSemantics.submodel_models_l A elem CM.1 ZFC).mpr CM
  let ZB := ZFC.models_zf_l CB
  let J := kp_pair_l (ZF.modelsKP ZB)
  let η : Env B 11 := ⟨fun i => ⟨ρ.bound i,params i⟩,fun _ => e 0⟩
  have move (φ : Formula 1 11) (hc : φ.FreeClosed) : Formula.satisfies η φ ↔ Formula.satisfies ρ φ := by
    exact (FirstOrderSemantics.submodel_formula_l A elem Z.1 ext φ hc η).trans
      (Formula.closed_env_l φ hc rfl)
  obtain ⟨src',tr',hw',cert',hwX,pX,qX,hX,yX,fX,tX,sX,pair',space',pos',neg',O',cover'⟩ :=
    (cr_rank_cover_input_sat_l ZB η).mp ((move _ cr_rank_cover_input_m_freeClosed).mpr sat)
  have access {x : M.Domain} (hx : Acc M.mem x) :
      ∀ y : B.Domain, y.val = x → Acc B.mem y := by
    induction hx with
    | intro x _ ih =>
      intro y eq
      refine .intro y (fun z hz => ih z.val ?_ z rfl)
      change M.mem z.val y.val at hz
      exact eq ▸ hz
  let N := smdl_structure_l J (R := η.bound 2) src'.1.2.1
  let w' : N.Domain := ⟨η.bound 3,hwX⟩
  let P' : N.Domain := ⟨η.bound 4,pX⟩
  let Q' : N.Domain := ⟨η.bound 5,qX⟩
  let H' : N.Domain := ⟨η.bound 6,hX⟩
  let Y' : N.Domain := ⟨η.bound 7,yX⟩
  let F' : N.Domain := ⟨η.bound 8,fX⟩
  let T' : N.Domain := ⟨η.bound 9,tX⟩
  let S' : N.Domain := ⟨η.bound 10,sX⟩
  have CN := cert'.native_l J ZB hw'
  have obtained := cr_force_cover_countable_pull_l CB src' tr' (access acc (η.bound 0) rfl)
    CN w' P' Q' H' Y' F' T' S' hw' pair' space' pos' neg' O' cover' e onto
  have arg : ∀ i : Fin 7, ([P',Q',w',Y',F',T',S'].get i).val = η.bound (cr_rank_cover_args_l i) :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))
  have sat' := (cr_rank_cover_sat_l ZB η src' tr' (fun i => [P',Q',w',Y',F',T',S'].get i)
    arg (ZFC.models_zf_l CN)).mpr obtained
  have arg₀ : ∀ i : Fin 7, ([P,Q,w,Y,F,T,S].get i).val = ρ.bound (cr_rank_cover_args_l i) :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))))))
  exact (cr_rank_cover_sat_l Z ρ src tr (fun i => [P,Q,w,Y,F,T,S].get i) arg₀
    (ZFC.models_zf_l (cert.native_l I Z hw))).mp ((move _ cr_rank_cover_closed_l).mp sat')

/-- 原秩的实际 ZFC 代码及其对同一偏序和同一两棵树的力迫断言。 -/
structure Cr_rank_cover_d (κ W c R ω P Q H Y F T S : M.Domain) : Prop where
  rank : V_d I κ W
  source : Smem_d I c W R
  theory : Zc_model_d I ω c W R
  omega_mem : M.mem ω W
  carrier_mem : M.mem P W
  order_mem : M.mem Q W
  witness_mem : M.mem H W
  letters_mem : M.mem Y W
  words_mem : M.mem F W
  positive_mem : M.mem T W
  negative_mem : M.mem S W
  cover : let N := smdl_structure_l I (R := R) source.1.2.1
    Cr_force_cover_d (M := N) ⟨P,carrier_mem⟩ ⟨Q,order_mem⟩
      ⟨ω,omega_mem⟩ ⟨Y,letters_mem⟩ ⟨F,words_mem⟩ ⟨T,positive_mem⟩ ⟨S,negative_mem⟩

end YesMetaZFC.SetTheory.Stationary
