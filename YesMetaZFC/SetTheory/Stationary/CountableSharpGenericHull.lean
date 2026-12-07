import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRank
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeDisjoint
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.Model.Forcing.Order.SubsetSyntax
import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace

section _merged_0_CountableSharpTreeRankSyntax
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
    obtain_dep ⟨τ,h0,h1,h2,h3,h4,force⟩ := h b hb ne
    exact ⟨τ,fun i => Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (Fin.cases h3
      (Fin.cases h4 (fun k => Fin.elim0 k))))) i,force⟩
  · intro h b hb ne
    obtain_dep ⟨τ,check,force⟩ := h b hb ne
    exact_pack ⟨τ,check 0,check 1,check 2,check 3,check 4,force⟩

noncomputable def cr_force_cover_m : Formula 1 7 :=
  cr_force_cover_fields_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem cr_force_cover_closed_l : cr_force_cover_m.FreeClosed :=
  cr_force_cover_fields_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

/-! ## 可数反射保留指定传递源中的原力迫覆盖 -/

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Cr_rank_cover_input_d / cr_rank_cover_input_m (a:11) bound in M using Z, Z.1, I :=
  ⟪Smem_d(a[1] ,a[0] ,a[2]) ∧ Formula.satisfies_isTransitive_iff(a[0]) ∧
    Formula.satisfies_isOmega_iff(a[3]) ∧ zc_model_sat_l(a[3] ,a[1] ,a[0] ,a[2]) ∧
    a[3] ∈ a[0] ∧ a[4] ∈ a[0] ∧ a[5] ∈ a[0] ∧ a[6] ∈ a[0] ∧ a[7] ∈ a[0] ∧ a[8] ∈ a[0] ∧ a[9] ∈ a[0] ∧ a[10] ∈ a[0] ∧
    Formula.satisfies_isCartesianProduct_iff(a[7] ,a[3] ,a[6]) ∧ fseq_space_sat_l(a[3] ,a[7] ,a[8]) ∧
    tree_sat_l(a[8] ,a[9]) ∧ tree_sat_l(a[8] ,a[10]) ∧ cond_order_sat_l(a[4] ,a[5] ,a[4]) ∧
    cr_force_cover_sat_l(a[4] ,a[5] ,a[3] ,a[7] ,a[8] ,a[9] ,a[10])⟫

private noncomputable def cr_rank_cover_args_l : Fin 7 → Fin 11 := fun i => [4,5,3,7,8,9,10].get i

private noncomputable def cr_rank_cover_m : Formula 1 11 :=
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两棵低秩树的覆盖由实际外部 ZFC 背景下传到含它们的传递 ZFC 源。
    外部可达性只涉及该源，反射后仍沿子结构成员关系保持。 -/
theorem Cr_force_cover_d.pull_l {X c R : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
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
  obtain_dep ⟨A,elem,params,ext,e,onto⟩ := FirstOrderSemantics.countable_parameters_l M Z.1 ρ.bound
  let B := FirstOrderSemantics.reduct A.structure_m
  let CB := (FirstOrderSemantics.submodel_models_l A elem CM.1 ZFC).mpr CM
  let ZB := ZFC.models_zf_l CB
  let J := kp_pair_l (ZF.modelsKP ZB)
  let η : Env B 11 := ⟨fun i => ⟨ρ.bound i,params i⟩,fun _ => e 0⟩
  have move (φ : Formula 1 11) (hc : φ.FreeClosed) : Formula.satisfies η φ ↔ Formula.satisfies ρ φ := by
    exact (FirstOrderSemantics.submodel_formula_l A elem Z.1 ext φ hc η).trans
      (Formula.closed_env_l φ hc rfl)
  obtain_dep ⟨src',tr',hw',cert',hwX,pX,qX,hX,yX,fX,tX,sX,pair',space',pos',neg',O',cover'⟩ :=
    (cr_rank_cover_input_sat_l ZB η).mp ((move _ cr_rank_cover_input_m_freeClosed).mpr sat)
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
  have obtained := cr_force_cover_countable_pull_l CB src' tr'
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
end _merged_0_CountableSharpTreeRankSyntax

section _merged_1_CountableSharpGenericHull
/-! # 泛型化的固定可数源包含同一互补树和覆盖力迫 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (Z₀ : M.Models ZF)

private set_predicate Cr_hull_trees_d / cr_hull_trees_m (w H Y F T S) in M using Z₀.1, (kp_pair_l (ZF.modelsKP Z₀)) :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Y,w,H) ∧ fseq_space_sat_l(w,Y,F) ∧
    tree_sat_l(F,T) ∧ tree_sat_l(F,S) ∧
    (∀ x, tp_projection_sat_l(w,w,Y,F,T,x) → ¬ tp_projection_sat_l(w,w,Y,F,S,x))⟫

end

/-- 泛型化保留原秩层、同一个可数初等坍塌及在地面构造的共同小泛型滤子。 -/
noncomputable def Cr_generic_source_d {ω : M.Domain} (hw : M.IsOmega ω) (c W P Q H Y F T S η ζ : M.Domain) : Prop :=
    (∀ x, Tp_projection_d I ω ω Y F T x → ¬ Tp_projection_d I ω ω Y F S x) ∧
    ∃ α R, V_d I α W ∧ M.IsLimitOrdinal α ∧ Smem_d I c W R ∧
    ∃ X d E j, M.TransitiveSet X ∧ M.CardinalLessOrEqual I X ω ∧
      ∃ (src : Smem_d I d X E) (theory : Zc_model_d I ω d X E), Smap_d I ω d c X W j ∧
      let N := smdl_structure_l I (R := E) src.1.2.1
      let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (theory.native_l I Z hw)))
      ∃ a : Fin 10 → N.Domain,
        (∀ i, Rd_entry_d (a i).val ([ω,P,Q,H,Y,F,T,S,η,ζ].get i) j) ∧
        (a 0).val = ω ∧ N.IsOmega (a 0) ∧ N.mem (a 0) (a 8) ∧ N.mem (a 8) (a 9) ∧
        Woodin_d J (a 9) ∧ Fseq_space_d J (a 0) (a 9) (a 1) ∧
        (∀ p q, Entry_d N p q (a 2) ↔ N.mem p (a 1) ∧ N.mem q (a 1) ∧ N.MemberSubset q p) ∧
        N.IsCartesianProduct J (a 4) (a 0) (a 3) ∧ Fseq_space_d J (a 0) (a 4) (a 5) ∧
        Tree_d (a 5) (a 6) ∧ Tree_d (a 5) (a 7) ∧
        Cr_force_cover_d (a 1) (a 2) (a 0) (a 4) (a 5) (a 6) (a 7) ∧
        ∃ O : Cond_order_d N (a 1) (a 2) (a 1),
        (∀ {G : N.Domain → Prop} (g : Generic_d N (a 1) (a 2) (a 1) G),
          let ZG := preserves_zf_l O (ZFC.models_zf_l (theory.native_l I Z hw)) g
          let L := extension_l N (ZFC.models_zf_l (theory.native_l I Z hw)) (a 1) (a 2) (a 1) G
          ∃ k : N.Domain → L.Domain, (∀ t, Gval_d N (a 1) (a 2) (a 1) G t (k t)) ∧
            let proj t := Tp_projection_d (kp_pair_l (ZF.modelsKP ZG)) (k (a 0)) (k (a 0)) (k (a 4)) (k (a 5)) (k t)
            ∀ x : L.Domain, Fn0_d (k (a 0)) (k (a 0)) x →
              (proj (a 6) x ↔ ¬ proj (a 7) x)) ∧
        ∃ (B U : N.Domain) (h : M.Domain), Fseq_space_d J (a 0) (a 8) B ∧
          (∀ p q, Entry_d N p q U ↔ N.mem p B ∧ N.mem q B ∧ N.MemberSubset q p) ∧
          Cond_order_d N B U B ∧ M.MemberSubset h B.val ∧
          Generic_d N B U B (fun p => M.mem p.val h)

/-- 同一可数传递源保留原互补树的覆盖力迫、Woodin 性与原坍缩偏序。
    小坍缩的滤子在地面用这个源的实际可数枚举生成，供后续全部实数任务共用。 -/
theorem Cr_rank_cover_d.hull_l {κ W c R ω P Q H Y F T S η ζ : M.Domain}
    (rank : Cr_rank_cover_d CM κ W c R ω P Q H Y F T S)
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (hζ : M.mem ζ W)
    (wd : Woodin_d I ζ) (wη : M.mem ω η) (ηζ : M.mem η ζ)
    (space : Fseq_space_d I ω ζ P)
    (order : ∀ p q, Entry_d M p q Q ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
    (pair : M.IsCartesianProduct I Y ω H) (words : Fseq_space_d I ω Y F)
    (pos : Tree_d F T) (neg : Tree_d F S)
    (disj : ∀ x, Tp_projection_d I ω ω Y F T x → ¬ Tp_projection_d I ω ω Y F S x) :
    Cr_generic_source_d CM hw c W P Q H Y F T S η ζ := by
  let s : Fin 10 → M.Domain := fun i => [ω,P,Q,H,Y,F,T,S,η,ζ].get i
  let tr := v_transitive_l I rank.rank
  have hη := tr ζ hζ η ηζ
  have own : ∀ i, M.mem (s i) W := Fin.cases rank.omega_mem (Fin.cases rank.carrier_mem
    (Fin.cases rank.order_mem (Fin.cases rank.witness_mem (Fin.cases rank.letters_mem
      (Fin.cases rank.words_mem (Fin.cases rank.positive_mem (Fin.cases rank.negative_mem
        (Fin.cases hη (Fin.cases hζ (fun i => Fin.elim0 i))))))))))
  obtain_dep ⟨B,finite,read⟩ := ZF.finite_params_l I Z hw s
  have low : M.MemberSubset B W := fun x hx => by
    obtain ⟨i,rfl⟩ := (read x).mp hx
    exact own i
  obtain_dep ⟨U,_,_,X,π,j,d,E,_,seed,_,_,tX,collapse,small,inverse,src,map⟩ :=
    selem_hull_collapse_l CM hw tr rank.source low (ZF.finite_countable_l I Z hw finite)
  have cert := rank.theory.pull_l Z hw src.1 map
  let N := smdl_structure_l I (R := E) src.1.2.1
  have total (i : Fin 10) : ∃ a : N.Domain, Rd_entry_d a.val (s i) j := by
    obtain_dep ⟨x,hx,edge⟩ := collapse.function.2.1 (s i) (seed (s i) ((read (s i)).mpr ⟨i,rfl⟩))
    exact ⟨⟨x,hx⟩,(inverse _ _).mpr edge⟩
  obtain_dep ⟨a,read_a⟩ := Classical.axiomOfChoice total
  have ZN := ZFC.models_zf_l (cert.native_l I Z hw)
  obtain_dep ⟨u,hu,_⟩ := KPi.exists_omega_l (ZF.models_kpi_l ZN)
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tX
  have wo := image_omega_l (hEN := Z.1) Subtype.val ni nf ZN
    (fun _ ne => KP.mem_minimal_exists_d (ZF.modelsKP Z) ne) hu
    (fun A => KP.difference_exists_d (ZF.modelsKP Z) A u.val)
  have eq : u.val = ω := Z.1.eq_of_same_members _ _ (fun n => ⟨wo.2 ω hw.1 n,hw.2 u.val wo.1 n⟩)
  have wX := eq ▸ u.property
  have wj := map.omega_l I Z hw tX tr src rank.source wX
  have w_eq := map.1.2 (a 0).val ω ω (read_a 0) wj
  have hwN : N.IsOmega (a 0) := (ni (eq.trans w_eq.symm)) ▸ hu
  let K := smdl_structure_l I (R := R) rank.source.1.2.1
  let ZK := ZFC.models_zf_l (rank.theory.native_l I Z hw)
  let J := kp_pair_l (ZF.modelsKP ZN)
  let J' := kp_pair_l (ZF.modelsKP ZK)
  let w : K.Domain := ⟨ω,rank.omega_mem⟩
  let p : K.Domain := ⟨P,rank.carrier_mem⟩
  let q : K.Domain := ⟨Q,rank.order_mem⟩
  let y : K.Domain := ⟨Y,rank.letters_mem⟩
  let f : K.Domain := ⟨F,rank.words_mem⟩
  let t : K.Domain := ⟨T,rank.positive_mem⟩
  let z : K.Domain := ⟨S,rank.negative_mem⟩
  let ρ : Env N 7 := ⟨fun i => [a 1,a 2,a 0,a 4,a 5,a 6,a 7].get i,fun _ => a 0⟩
  let ξ : Env K 7 := ⟨fun i => [p,q,w,y,f,t,z].get i,fun _ => w⟩
  have edges : ∀ i, Rd_entry_d (ρ.bound i).val (ξ.bound i).val j :=
    Fin.cases (read_a 1) (Fin.cases (read_a 2) (Fin.cases (read_a 0) (Fin.cases (read_a 4)
      (Fin.cases (read_a 5) (Fin.cases (read_a 6) (Fin.cases (read_a 7) (fun i => Fin.elim0 i)))))))
  have tr₀ := smap_source_l I Z hw src.1 rank.source.1 map cr_force_cover_m cr_force_cover_closed_l ρ ξ edges
  have sat := (cr_force_cover_sat_l ZK.1 ξ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr rank.cover
  have cover := (cr_force_cover_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
    (tr₀.mpr sat)
  let b : K.Domain := ⟨η,hη⟩
  let k : K.Domain := ⟨ζ,hζ⟩
  have ki : Function.Injective (Subtype.val : K.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have kf := smem_full_l I rank.source tr
  have kw : K.IsOmega w := by
    let nw : Nonempty {x // M.mem x W} := ⟨w⟩
    let γ : Env (rt_model_l W nw) 1 := ⟨fun _ => w,fun _ => w⟩
    exact (Formula.satisfies_isOmega_iff (⟨γ.bound,γ.free⟩ : Env K 1) .newest).mp
      ((smem_formula_l I rank.source nw (Formula.isOmega .newest) γ).mp
        ((Formula.satisfies_isOmega_iff γ .newest).mpr (rt_omega_l tr nw Z.1 w hw)))
  obtain ⟨P₀,space₀⟩ := ZF.fseq_space_exists_l J' ZK kw k
  have image := image_fseq_l ZK Z Subtype.val ki kf kw hw space₀
  have p_eq : P₀ = p := ki (Z.1.eq_of_same_members P₀.val P (fun t => (image t).trans (space t).symm))
  have kp : Fseq_space_d J' w k p := p_eq ▸ space₀
  have kq (x y : K.Domain) : Entry_d K x y q ↔ K.mem x p ∧ K.mem y p ∧ K.MemberSubset y x := by
    have mem (a : K.Domain) : M.mem a.val P ↔ K.mem a p := @image_member_l K M Subtype.val ki kf a p
    have sub : M.MemberSubset y.val x.val ↔ K.MemberSubset y x := @image_subset_iff_l K M Subtype.val ki kf y x
    exact (image_entry_iff_l Subtype.val ki kf (KP.exists_pair (ZF.modelsKP ZK)) Z.1 x y q).trans
      ((order x.val y.val).trans (and_congr (mem x) (and_congr (mem y) sub)))
  -- 同一个初等图读取 Woodin 性、两个坍缩参数的顺序及原树所用的大偏序。
  let γ : Env N 5 := ⟨fun i => [a 0,a 8,a 9,a 1,a 2].get i,fun _ => a 0⟩
  let τ : Env K 5 := ⟨fun i => [w,b,k,p,q].get i,fun _ => w⟩
  have edge : ∀ i, Rd_entry_d (γ.bound i).val (τ.bound i).val j :=
    Fin.cases (read_a 0) (Fin.cases (read_a 8) (Fin.cases (read_a 9) (Fin.cases (read_a 1)
      (Fin.cases (read_a 2) (fun i => Fin.elim0 i)))))
  have move (φ : Formula 1 5) (cl : φ.FreeClosed) := smap_source_l I Z hw src.1 rank.source.1 map φ cl γ τ edge
  have nw : Woodin_d J (a 9) := (woodin_sat_l J ZN.1 γ (.bound 2)).mp
    ((move _ (woodin_closed_l _ rfl)).mpr ((woodin_sat_l J' ZK.1 τ (.bound 2)).mpr
      (wd.rank_l Z rank.source rank.rank lim ZK k)))
  have np : Fseq_space_d J (a 0) (a 9) (a 1) := (fseq_space_sat_l J ZN.1 γ (.bound 0) (.bound 2) (.bound 3)).mp
    ((move _ (fseq_space_m_freeClosed _ _ _ rfl rfl rfl)).mpr
      ((fseq_space_sat_l J' ZK.1 τ (.bound 0) (.bound 2) (.bound 3)).mpr kp))
  have nq := (co_subset_sat_l ZN.1 γ (.bound 3) (.bound 4)).mp
    ((move _ (co_subset_m_freeClosed _ _ rfl rfl)).mpr ((co_subset_sat_l ZK.1 τ (.bound 3) (.bound 4)).mpr kq))
  have aη : N.mem (a 0) (a 8) := (Formula.satisfies_mem_iff γ (.bound 0) (.bound 1)).mp
    ((move (.mem (.bound 0) (.bound 1)) (by simp [Definitional.Formula.FreeClosed])).mpr
      ((Formula.satisfies_mem_iff τ (.bound 0) (.bound 1)).mpr ((@image_member_l K M Subtype.val ki kf w b).mp wη)))
  have aζ : N.mem (a 8) (a 9) := (Formula.satisfies_mem_iff γ (.bound 1) (.bound 2)).mp
    ((move (.mem (.bound 1) (.bound 2)) (by simp [Definitional.Formula.FreeClosed])).mpr
      ((Formula.satisfies_mem_iff τ (.bound 1) (.bound 2)).mpr ((@image_member_l K M Subtype.val ki kf b k).mp ηζ)))
  let H₀ : K.Domain := ⟨H,rank.witness_mem⟩
  obtain ⟨Y₀,pair₀⟩ := ZF.exists_cartesianProduct ZK J' w H₀
  have ip := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) Subtype.val ki kf pair₀
  have ey : Y₀ = y := ki (Z.1.eq_of_same_members Y₀.val Y (fun v => (ip v).trans (pair v).symm))
  have pairK : K.IsCartesianProduct J' y w H₀ := ey ▸ pair₀
  obtain ⟨F₀,words₀⟩ := ZF.fseq_space_exists_l J' ZK kw y
  have ifs := image_fseq_l ZK Z Subtype.val ki kf kw hw words₀
  have ef : F₀ = f := ki (Z.1.eq_of_same_members F₀.val F (fun v => (ifs v).trans (words v).symm))
  have wordsK : Fseq_space_d J' w y f := ef ▸ words₀
  have tree (U : K.Domain) (hU : Tree_d F U.val) : Tree_d f U := by
    have mem (a b : K.Domain) := @image_member_l K M Subtype.val ki kf a b
    exact ⟨fun s hs => (mem s f).mp (hU.1 _ ((mem s U).mpr hs)),fun s hs r hr sub =>
      (mem r U).mp (hU.2 _ ((mem s U).mpr hs) _ ((mem r f).mpr hr)
        ((@image_subset_iff_l K M Subtype.val ki kf r s).mpr sub))⟩
  have no x (ht : Tp_projection_d J' w w y f t x) (hs : Tp_projection_d J' w w y f z x) :=
    disj x.val (Tp_projection_d.image_l ZK Z Subtype.val ki kf pairK ht)
      (Tp_projection_d.image_l ZK Z Subtype.val ki kf pairK hs)
  let ξ₀ : Env K 6 := ⟨fun i => [w,H₀,y,f,t,z].get i,fun _ => w⟩
  let ρ₀ : Env N 6 := ⟨fun i => [a 0,a 3,a 4,a 5,a 6,a 7].get i,fun _ => a 0⟩
  have edges₀ : ∀ i, Rd_entry_d (ρ₀.bound i).val (ξ₀.bound i).val j :=
    Fin.cases (read_a 0) (Fin.cases (read_a 3) (Fin.cases (read_a 4) (Fin.cases (read_a 5)
      (Fin.cases (read_a 6) (Fin.cases (read_a 7) (fun i => Fin.elim0 i))))))
  let ψ := cr_hull_trees_m (.bound 0 : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have ψc : ψ.FreeClosed := cr_hull_trees_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  have source := (cr_hull_trees_sat_l ZK ξ₀ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mpr
    ⟨pairK,wordsK,tree t pos,tree z neg,no⟩
  obtain_dep ⟨pairN,wordsN,posN,negN,noN⟩ :=
    (cr_hull_trees_sat_l ZN ρ₀ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).mp
      ((smap_source_l I Z hw src.1 rank.source.1 map ψ ψc ρ₀ ξ₀ edges₀).mpr source)
  have ON : Cond_order_d N (a 1) (a 2) (a 1) :=
    ⟨fun p hp => (nq p p).mpr ⟨hp,hp,fun _ h => h⟩,
      fun p q r hp _ hr pq qr => (nq p r).mpr
        ⟨hp,hr,fun x hx => ((nq p q).mp pq).2.2 x (((nq q r).mp qr).2.2 x hx)⟩,
      fun p _ h => (KP.mem_irrefl_d (ZF.modelsKP ZN) (a 1) ((nq p (a 1)).mp h).2.1).elim⟩
  refine_pack ⟨disj,κ,R,rank.rank,lim,rank.source,X,d,E,j,tX,small,src,cert,map,a,read_a,w_eq,hwN,aη,aζ,nw,np,nq,
    pairN,wordsN,posN,negN,cover,ON,?_,?_⟩
  · intro G g
    let ZG := preserves_zf_l ON ZN g
    obtain_dep ⟨p,hp⟩ := g.inhabited
    obtain_dep ⟨k,kc,kf,ki⟩ := check_map_l ON ZN g hp
    have kv x := (gval_check_map_l ON ZN g hp k kc x (k x)).mpr rfl
    have wG := image_omega_l (hEN := ZG.1) k ki kf ZN (internal_foundation_l ON ZN g) hwN
      (fun D => KP.difference_exists_d (ZF.modelsKP ZG) D (k (a 0)))
    have no := tp_disjoint_image_l ZN ZG k ki kf hwN wG (ZFC.dc_l J (cert.native_l I Z hw) hwN)
      pairN pairN wordsN wordsN posN negN noN
    have total := cover.truth_l (cert.native_l I Z hw) ON g k kv
    exact ⟨k,kv,fun x hx => ⟨no x,fun hn => (total x hx).resolve_right hn⟩⟩
  -- 用该源的实际可数枚举同时遇到小坍缩的全部源内稠密集。
  · obtain_dep ⟨B,bs⟩ := ZF.fseq_space_exists_l J ZN hwN (a 8)
    obtain_dep ⟨U,ord,O,_⟩ := subset_order_l N ZN B
    obtain_dep ⟨o,empty,ow⟩ := hwN.1.1
    have fo : N.IsSetFunctionFromTo J o o (a 8) := ⟨(Structure.IsSequenceOfLength.empty J empty).2.1,
      (Structure.IsSequenceOfLength.empty J empty).2.2,fun i hi => (empty i hi).elim⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,_,_,_,_,sub,_,gen⟩ :=
      gn_source_branch_l Z hw (ZFC.dc_l I CM hw) src tX ZN small B U o O ((bs o).mpr ⟨o,ow,fo⟩)
    exact_pack ⟨B,U,h,bs,ord,O,sub,gen⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpGenericHull
