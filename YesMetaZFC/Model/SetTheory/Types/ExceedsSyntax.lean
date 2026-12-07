import YesMetaZFC.Model.SetTheory.Types.SubtypeWitness
import YesMetaZFC.Model.SetTheory.Types.Embedding
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 原子类型输入元组的实际重排传输

小域排列在域外按恒等延拓。随后逆向复合原实现排列，并重新构造完整
平坦赋值；原目标类型、实现模型和实现元组保持为同一组已给对象。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "Q" => kp_pair_l (ZF.modelsKP hZF)
local_alias "K" => fp_interpretation_l (ZF.models_kpi_l hZF)

/-- 任意子域上的双射在其外取恒等；不需要域是外部有限集。 -/
theorem tp_extend_l {n m ψ : M.Domain} (included : M.MemberSubset n m)
    (bij : M.IsSetBijectionFromTo Q ψ n n) :
    ∃ θ, M.IsSetBijectionFromTo Q θ m m ∧
      ∀ i j, Rd_entry_d i j θ ↔ Rd_entry_d i j ψ ∨ (M.mem i m ∧ ¬ M.mem i n ∧ j = i) := by
  classical
  let ρ : Env M 2 := ⟨Fin.cases n (fun _ => ψ),fun _ => n⟩
  let φ : BinarySchema 2 := { code := closedₛ set[4] ⟪
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,⌜(.newest : Term 4)⌝ₛ,⌜(.bound 3 : Term 4)⌝ₛ) ∨
      (¬ (⌜(.bound 1 : Term 4)⌝ₛ ∈ ⌜(.bound 2 : Term 4)⌝ₛ) ∧
        ⌜(.newest : Term 4)⌝ₛ = ⌜(.bound 1 : Term 4)⌝ₛ)⟫ }
  have sat i j : φ.denote ρ i j ↔ Rd_entry_d i j ψ ∨ (¬ M.mem i n ∧ j = i) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,rd_entry0_sat_l hZF.1,
      Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq hZF.1]
    rfl
  obtain_dep ⟨θ,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF Q φ ρ (source := m) (target := m)
    (fun i _ => by
      by_cases hi : M.mem i n
      · obtain_dep ⟨j,_,ij⟩ := bij.1.1.2.2 i hi
        exact ⟨j,(sat i j).mpr (Or.inl ij)⟩
      · exact ⟨i,(sat i i).mpr (Or.inr ⟨hi,rfl⟩)⟩)
    (fun i _ x y hx hy => by
      rcases (sat i x).mp hx with hx | ⟨hi,ex⟩ <;> rcases (sat i y).mp hy with hy | ⟨hj,ey⟩
      · exact bij.1.1.1.2 i x y hx hy
      · exact (hj (bij.1.1.input_mem_of_pairMember hx)).elim
      · exact (hi (bij.1.1.input_mem_of_pairMember hy)).elim
      · exact ex.trans ey.symm)
    (fun i j hi hj => ((sat i j).mp hj).elim
      (fun h => included j (bij.1.1.output_mem_of_pairMember h)) (fun h => h.2.symm ▸ hi))
  have entries i j : Rd_entry_d i j θ ↔ Rd_entry_d i j ψ ∨ (M.mem i m ∧ ¬ M.mem i n ∧ j = i) :=
    (graph i j).trans ⟨fun ⟨hi,h⟩ => ((sat i j).mp h).elim Or.inl (fun h => Or.inr ⟨hi,h⟩),
      fun h => h.elim (fun h => ⟨included i (bij.1.1.input_mem_of_pairMember h),(sat i j).mpr (Or.inl h)⟩)
        (fun ⟨hi,h⟩ => ⟨hi,(sat i j).mpr (Or.inr h)⟩)⟩
  refine ⟨θ,⟨⟨fn,?_⟩,?_⟩,entries⟩
  · intro i j x hx hy
    rcases (entries i x).mp hx with hx | ⟨_,hi,ex⟩ <;>
      rcases (entries j x).mp hy with hy | ⟨_,hj,ey⟩
    · exact bij.1.2 i j x hx hy
    · exact (hj (ey ▸ bij.1.1.output_mem_of_pairMember hx)).elim
    · exact (hi (ex ▸ bij.1.1.output_mem_of_pairMember hy)).elim
    · exact ex.symm.trans ey
  · intro j hj
    by_cases hn : M.mem j n
    · obtain_dep ⟨i,hi,ij⟩ := bij.2 j hn
      exact ⟨i,included i hi,(entries i j).mpr (Or.inl ij)⟩
    · exact ⟨j,hj,(entries j j).mpr (Or.inr ⟨hj,hn,rfl⟩)⟩

/-- 输入元组改变排列，目标 w 和同一实现见证保持不变。 -/
theorem Ts_at_d.input_permute_l {ω δ n r s m U D w ν ψ : M.Domain}
    (witness : Ts_at_d hZF ω δ n s m U D w ν) (hw : M.IsOmega ω)
    (included : M.MemberSubset n m) (bij : M.IsSetBijectionFromTo Q ψ n n)
    (points : ∀ i j x, Rd_entry_d i j ψ → (Rd_entry_d i x r ↔ Rd_entry_d j x s)) :
    Ts_at_d hZF ω δ n r m U D w ν := by
  obtain_dep ⟨A,c,R,t,g,h,π,rank,model,type,fg,fh,realized,original,bijπ,perm⟩ := witness
  obtain_dep ⟨θ,bijθ,extend⟩ := tp_extend_l hZF included bij
  obtain ⟨g₀,cut⟩ := ZF.exists_restriction hZF K g m
  have fm := hw.transitive (ZF.modelsKP hZF) m type.finite
  have fg₀ := cut.isSetFunctionFromTo fg fm
  obtain_dep ⟨θK,fθK,recode⟩ := fn_recode_l Q K hZF bijθ.1.1
  obtain_dep ⟨v,fv,composition⟩ := ZF.exists_compositionFunction hZF K fθK fg₀
  obtain_dep ⟨g',fill,fg'⟩ := senv_fill_exists_l K hZF fv type.point
  have filled i x (hi : M.mem i m) : M.PairMember K i x g' ↔ M.PairMember K i x v := by
    exact (fill.2 i x).trans ⟨fun h => h.2.elim And.right (fun h => (h.1 hi).elim),
      fun hx => ⟨fm i hi,Or.inl ⟨hi,hx⟩⟩⟩
  have renamed i j x (ij : Rd_entry_d i j θ) :
      M.PairMember K i x g' ↔ M.PairMember K j x g := by
    have hi := bijθ.1.1.input_mem_of_pairMember ij
    have hj := bijθ.1.1.output_mem_of_pairMember ij
    refine (filled i x hi).trans ((composition i x).trans ⟨?_,?_⟩)
    · rintro ⟨_,z,iz,zx⟩
      have eq := bijθ.1.1.1.2 i z j ((recode i z).mp iz) ij
      exact eq ▸ ((cut.2 z x).mp zx).2
    · intro hx
      exact ⟨hi,j,(recode i j).mpr ij,(cut.2 j x).mpr ⟨hj,hx⟩⟩
  have newOriginal i x (hi : M.mem i n) : Rd_entry_d i x r ↔ M.PairMember K i x g' := by
    obtain_dep ⟨j,hj,ij⟩ := bij.1.1.2.2 i hi
    exact (points i j x ij).trans ((original j x hj).trans
      (renamed i j x ((extend i j).mpr (Or.inl ij))).symm)
  obtain_dep ⟨θi,inverse,back⟩ := ZF.exists_inverseBijectionWithPairs hZF Q bijθ
  obtain_dep ⟨π',fπ',composed⟩ := ZF.exists_compositionFunction hZF Q bijπ.1.1 inverse.1.1
  have bijπ' : M.IsSetBijectionFromTo Q π' m m := by
    refine ⟨⟨fπ',?_⟩,?_⟩
    · intro i j x hx hy
      obtain_dep ⟨_,a,ia,ax⟩ := (composed i x).mp hx
      obtain_dep ⟨_,b,jb,bx⟩ := (composed j x).mp hy
      have eq := inverse.1.2 a b x ax bx
      exact bijπ.1.2 i j a ia (eq.symm ▸ jb)
    · intro x hx
      obtain_dep ⟨j,hj,jx⟩ := inverse.2 x hx
      obtain_dep ⟨i,hi,ij⟩ := bijπ.2 j hj
      exact ⟨i,hi,(composed i x).mpr ⟨hi,j,ij,jx⟩⟩
  refine_pack ⟨A,c,R,t,g',h,π',rank,model,type,fg',fh,realized,newOriginal,bijπ',fun i hi x hx => ?_⟩
  constructor
  · intro ix
    obtain_dep ⟨j,hj,ij,jx⟩ := (perm i hi x hx).mp ix
    obtain_dep ⟨k,hk,kj⟩ := bijθ.2 j hj
    exact ⟨k,hk,(composed i k).mpr ⟨hi,j,ij,(back j k).mpr kj⟩,(renamed k j x kj).mpr jx⟩
  · rintro ⟨k,_,ik,kx⟩
    obtain_dep ⟨_,j,ij,jk⟩ := (composed i k).mp ik
    exact (perm i hi x hx).mpr ⟨j,bijπ.1.1.output_mem_of_pairMember ij,ij,
      (renamed k j x ((back j k).mp jk)).mp kx⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 完整实际类型对原前缀的子类型见证

沿同一个实际全赋值缩短输入前缀，保留目标完整类型、元组及恒等排列。
目标可以增加任意内部有限多个变量，不限于只增一位。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem ts_at_prefix_l {ω ν A c R q m s r δ U D w : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I ν A) (model : Smem_d I c A R)
    (type : Tt_realized_d I ω c A R m r δ U D w) (sub : M.MemberSubset q m)
    (kept : ∀ i x, M.mem i q → (Rd_entry_d i x s ↔ Rd_entry_d i x r)) :
    Ts_at_d hZF ω δ q s m U D w ν := by
  obtain_dep ⟨B,d,H,t,f,g,π,hB,lower,actual,ff,fg,graph,orig,bij,perm⟩ := ts_at_self_l hZF hw rank model type
  exact_pack ⟨B,d,H,t,f,g,π,hB,lower,actual,ff,fg,graph,
    fun i x hi => (kept i x hi).trans (orig i x (sub i hi)),bij,perm⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 定义 3.9 的超过关系

原类型与候选类型使用同一指定常量。低层保留完整元组与实际排列，
秩间隔使用原 ν+1<η；并给出同一元组、恒等排列的实际构造入口。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Tx_exceeds_d (hZF : M.Models ZF) (ω δ κ n U D u τ m V W w : M.Domain) : Prop :=
  let I := kp_pair_l (ZF.modelsKP hZF)
  M.mem κ τ ∧ M.MemberSubset n m ∧ ∃ η Y c R s, V_d I η Y ∧ Smem_d I c Y R ∧
    Tt_realized_d I ω c Y R n s δ U D u ∧ ∃ ν μ, M.SuccessorOf μ ν ∧ M.mem μ η ∧
      Ts_at_d hZF ω δ n s m V W w ν

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem tx_exceeds_same_l {ω δ κ n U D u τ V W w η Y c R ν A d S μ s : M.Domain}
    (hω : M.IsOmega ω) (hκτ : M.mem κ τ) (hY : V_d I η Y) (upper : Smem_d I c Y R)
    (hu : Tt_realized_d I ω c Y R n s δ U D u) (hA : V_d I ν A) (lower : Smem_d I d A S)
    (hw : Tt_realized_d I ω d A S n s δ V W w) (hs : M.SuccessorOf μ ν) (hμη : M.mem μ η) :
    Tx_exceeds_d hZF ω δ κ n U D u τ n V W w :=
  ⟨hκτ, fun _ h => h, η, Y, c, R, s, hY, upper, hu, ν, μ, hs, hμη, ts_at_self_l hZF hω hA lower hw⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 超过关系的背景原公式

保留真实低层实现、全部原坐标和任意内部有限排列；高度间隙仍为 ν+1<η。
仅重写语法，既不缩减排列，也不预设新类型的最后坐标。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "K" => fp_interpretation_l (ZF.models_kpi_l hZF)

set_predicate Tp_perm_raw_formula_d / tp_perm_raw_m (m A π g h) in M using K, hZF.1 satisfies tp_perm_raw_formula_l :=
  ⟪∀ i ∈ m, ∀ x ∈ A, Formula.satisfies_orderedPairMem_iff(i, x, h) ↔ (∃ j ∈ m, rd_entry0_sat_l(i, j, π) ∧
    Formula.satisfies_orderedPairMem_iff(j, x, g))⟫

theorem tp_perm_raw_sat_l {d} (ρ : Env M d) (m A π g h : Term d) :
    Formula.satisfies ρ (tp_perm_raw_m m A π g h) ↔ Tp_perm_d K
      (m.eval ρ) (A.eval ρ) (π.eval ρ) (g.eval ρ) (h.eval ρ) := by
  simp only [tp_perm_raw_m, Tp_perm_d, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, Formula.satisfies_orderedPairMem_iff K,
    rd_entry0_sat_l hZF.1, Definitional.Term.eval_weaken]
  rfl

set_predicate Ts_at0_formula_d / ts_at0_m (ω δ n s m U D w ν) bound in M
    using hZF, hZF.1, (ZF.modelsKP hZF) :=
  ⟪∃ A c R r g h π,
    v_sat_l[kpair_convention_l, I] (ν, A) ∧ smem_sat_l[kpair_convention_l, I] (c, A, R) ∧
    tt_realized_sat_l[I] (ω, c, A, R, m, r, δ, U, D, w) ∧
    Formula.satisfies_isFunctionFromTo_iff[FlatPairing.convention, K] (g, ω, A) ∧
    Formula.satisfies_isFunctionFromTo_iff[FlatPairing.convention, K] (h, m, A) ∧
    sx_graph_sat_l[kpair_convention_l, FlatPairing.convention, I, K] (r, h) ∧
    (∀ i x, i ∈ n → (rd_entry0_sat_l(i, x, s) ↔
      Formula.satisfies_orderedPairMem_iff[FlatPairing.convention, K] (i, x, g))) ∧
    Formula.satisfies_isBijectionFromTo_iff[kpair_convention_l, I] (π, m, m) ∧
    tp_perm_raw_sat_l(m, A, π, g, h)⟫

theorem ts_at0_closed_l : ts_at0_m.FreeClosed := ts_at0_m_freeClosed

noncomputable def ts_at_m {d} (ω δ n s m U D w ν : Term d) : Formula 1 d :=
  ts_at0_m.bind (fun i => [ω, δ, n, s, m, U, D, w, ν].get i)

@[simp] theorem ts_at_closed_l {d} (ω δ n s m U D w ν : Term d)
    (hw : ω.freeSupport = []) (hδ : δ.freeSupport = []) (hn : n.freeSupport = []) (hs : s.freeSupport = [])
    (hm : m.freeSupport = []) (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hu : w.freeSupport = [])
    (hν : ν.freeSupport = []) : (ts_at_m ω δ n s m U D w ν).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr ts_at0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hw, hδ, hn, hs, hm, hU, hD, hu, hν, fun i => Fin.elim0 i⟩

theorem ts_at_sat_l {d} (ρ : Env M d) (ω δ n s m U D w ν : Term d) :
    Formula.satisfies ρ (ts_at_m ω δ n s m U D w ν) ↔ Ts_at_d hZF
      (ω.eval ρ) (δ.eval ρ) (n.eval ρ) (s.eval ρ) (m.eval ρ) (U.eval ρ) (D.eval ρ) (w.eval ρ) (ν.eval ρ) := by
  simp only [ts_at_m, Formula.satisfies_bind, ts_at0_m, Ts_at_d, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    v_sat_l I hZF.1, smem_sat_l I, tt_realized_sat_l I (ZF.modelsKP hZF),
    Formula.satisfies_isFunctionFromTo_iff K hZF.1, sx_graph_sat_l I K,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Formula.satisfies_iff_iff,
    rd_entry0_sat_l hZF.1, Formula.satisfies_orderedPairMem_iff K,
    Formula.satisfies_isBijectionFromTo_iff I hZF.1, tp_perm_raw_sat_l hZF, Definitional.Term.eval_weaken]
  rfl

set_predicate Tx_exceeds0_formula_d / tx_exceeds0_m (ω δ κ n U D u τ m V W w) bound in M using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies tx_exceeds0_formula_l :=
  ⟪κ ∈ τ ∧ n ⊆ m ∧ (∃ η Y c R s, v_sat_l(η, Y) ∧ smem_sat_l(c, Y, R) ∧
    tt_realized_sat_l(ω, c, Y, R, n, s, δ, U, D, u) ∧ (∃ ν μ, Formula.satisfies_isSuccessor_iff(μ, ν) ∧
    μ ∈ η ∧ ts_at_sat_l(ω, δ, n, s, m, V, W, w, ν)))⟫

theorem tx_exceeds0_closed_l : tx_exceeds0_m.FreeClosed := by
  simp -implicitDefEqProofs [tx_exceeds0_m, Definitional.Formula.FreeClosed]

noncomputable def tx_exceeds_m {d} (ω δ κ n U D u τ m V W w : Term d) : Formula 1 d :=
  tx_exceeds0_m.bind (fun i => [ω, δ, κ, n, U, D, u, τ, m, V, W, w].get i)

@[simp] theorem tx_exceeds_closed_l {d} (ω δ κ n U D u τ m V W w : Term d)
    (hω : ω.freeSupport = []) (hδ : δ.freeSupport = []) (hκ : κ.freeSupport = []) (hn : n.freeSupport = [])
    (hU : U.freeSupport = []) (hD : D.freeSupport = []) (hu : u.freeSupport = []) (hτ : τ.freeSupport = [])
    (hm : m.freeSupport = []) (hV : V.freeSupport = []) (hW : W.freeSupport = []) (hw : w.freeSupport = []) :
    (tx_exceeds_m ω δ κ n U D u τ m V W w).FreeClosed := by
  apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ _).mpr tx_exceeds0_closed_l
  simp only [Fin.forall_fin_succ]
  exact_pack ⟨hω, hδ, hκ, hn, hU, hD, hu, hτ, hm, hV, hW, hw, fun i => Fin.elim0 i⟩

theorem tx_exceeds_sat_l {d} (ρ : Env M d) (ω δ κ n U D u τ m V W w : Term d) :
    Formula.satisfies ρ (tx_exceeds_m ω δ κ n U D u τ m V W w) ↔ Tx_exceeds_d hZF
      (ω.eval ρ) (δ.eval ρ) (κ.eval ρ) (n.eval ρ) (U.eval ρ) (D.eval ρ) (u.eval ρ)
      (τ.eval ρ) (m.eval ρ) (V.eval ρ) (W.eval ρ) (w.eval ρ) := by
  rw [tx_exceeds_m, Formula.satisfies_bind]
  exact tx_exceeds0_formula_l hZF _


end YesMetaZFC.SetTheory.Internal
