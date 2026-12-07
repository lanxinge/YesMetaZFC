import YesMetaZFC.Model.SetTheory.Multiverse.Observation
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Relations.CollectCode
import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 从原公式构造背景中的可定义类 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal
universe u

private theorem mv_assign_l (B : Mv_bg_m.{u}) (M : B.world_m)
    (a : M.native_l.Domain) {n : Nat} (v : Fin n → B.model.Domain)
    (x : Fin n → M.native_l.Domain) (vi : Function.Injective v)
    (vw : ∀ i, B.model.mem (v i) B.omega) :
    ∃ f, B.model.IsSetFunctionFromTo B.pair_l f B.omega M.carrier ∧
      (∀ i, B.model.PairMember B.pair_l (v i) (x i).val f) ∧
      ∀ t, B.model.mem t B.omega → (∀ i, v i ≠ t) → B.model.PairMember B.pair_l t a.val f := by
  induction n with
  | zero =>
    obtain_dep ⟨f,hf,read⟩ := ZF.exists_constantFunction B.zf B.pair_l (source := B.omega) a.property
    exact ⟨f,hf,fun i => Fin.elim0 i,fun t ht _ => (read t a.val).mpr ⟨ht,rfl⟩⟩
  | succ n ih =>
    obtain_dep ⟨f,hf,hv,ha⟩ := ih (fun i => v i.succ) (fun i => x i.succ)
      (fun _ _ e => Fin.succ_inj.mp (vi e)) (fun i => vw i.succ)
    obtain_dep ⟨g,hg,fg⟩ := senv_update_exists_l B.pair_l B.zf hf (vw 0) (x 0).property
    refine ⟨g,fg,?_,?_⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · exact (hg.2 _ _).mpr (.inl ⟨rfl,rfl⟩)
      · exact (hg.2 _ _).mpr (.inr ⟨fun e => Fin.succ_ne_zero i (vi e),hv i⟩)
    · intro t ht hn
      exact (hg.2 _ _).mpr (.inr ⟨(hn 0).symm,ha t ht (fun i => hn i.succ)⟩)

/-- 编译实际公式，并在写入指定槽位后用同一参数填满赋值。背景的 ω 可非标准。 -/
theorem mv_source_code_l (B : Mv_bg_m.{u}) (M : B.world_m) {n : Nat}
    (φ : Formula 1 n) (hφ : φ.FreeClosed) :
    ∃ q, Mv_code_m.formula_d (I := B.pair_l) B.omega q ∧
      ∀ (a : M.native_l.Domain) (x : Fin n → M.native_l.Domain),
        M.holds_d B.omega q a.val (List.ofFn fun i => (x i).val) ↔
          Formula.satisfies ⟨x,fun _ => a⟩ φ := by
  let K := ZF.modelsKP B.zf
  obtain_dep ⟨q,m,F,r,v,hq,hv,sem⟩ := source_compile_l B.pair_l B.zf B.natural φ hφ
  obtain ⟨E,hE⟩ := ZF.exists_functionSpace B.zf B.pair_l B.omega M.carrier
  have vi : Function.Injective v := fun i j e => Fin.ext (num_injective_l K (hv i) (e.symm ▸ hv j))
  have vw i := num_mem_l B.zf.1 B.natural (hv i)
  refine ⟨q,⟨m,F,r,hq⟩,fun a x => ?_⟩
  let l := List.ofFn (fun i => (x i).val)
  let ρ : Env M.native_l n := ⟨x,fun _ => a⟩
  let cast (i : Fin n) : Fin l.length := ⟨i.val,by simpa only [l,List.length_ofFn] using i.isLt⟩
  have read f (hf : B.model.IsSetFunctionFromTo B.pair_l f B.omega M.carrier)
      (row : ∀ i, B.model.PairMember B.pair_l (v i) (x i).val f) :
      Satisfies_d B.pair_l B.omega M.code q f ↔ Formula.satisfies ρ φ :=
    (satisfies_decode_l B.pair_l B.zf.1 M.spec hq hE).trans
      (sem M.carrier M.rel M.spec.2.1 E hE f ((hE f).mpr hf) ρ row)
  constructor
  · rintro ⟨f,hf,rows,_,hs⟩
    exact (read f hf (fun i => by simpa [l,cast] using rows (cast i) (v i) (hv i))).mp hs
  · intro h
    obtain_dep ⟨f,hf,rows,deflt⟩ := mv_assign_l B M a v x vi vw
    refine ⟨f,hf,?_,?_,(read f hf rows).mpr h⟩
    · intro j t hj
      let i : Fin n := ⟨j.val,by simpa only [l,List.length_ofFn] using j.isLt⟩
      have e := num_unique_l B.zf.1 (hv i) hj
      have hx : l.get j = (x i).val := by simp [l,i]
      exact hx.symm ▸ e ▸ rows i
    · intro t ht hn
      exact deflt t ht (fun i e => hn (cast i) (e ▸ hv i))

/-- 分离一个原公式定义的类，同时返回该公式的背景码语义。 -/
theorem mv_define_l (B : Mv_bg_m.{u}) (M : B.world_m) (a : M.native_l.Domain)
    (φ : Formula 1 2) (hφ : φ.FreeClosed) :
    ∃ A, M.defines_d B.omega A ∧ ∀ x : M.native_l.Domain,
      B.model.mem x.val A ↔ Formula.satisfies ⟨Fin.cases x (fun _ => a),fun _ => a⟩ φ := by
  let ρ : Env B.model 3 := ⟨fun i => [M.carrier,M.rel,a.val].get i,fun _ => a.val⟩
  let t : Fin 2 → Term 4 := Fin.cases .newest (fun _ => .bound 3)
  let ψ := rr_rel_m kpair_convention_l φ (.bound 1) (.bound 2) t
  have hψ : ψ.FreeClosed :=
    rr_rel_closed_l _ φ hφ _ _ _ rfl rfl (Fin.cases rfl (fun _ => rfl))
  let P : UnarySchema 3 := {code := closedₛ[hψ] ψ}
  obtain ⟨A,hA⟩ := ZF.separation_exists_d B.zf P ρ M.carrier
  obtain_dep ⟨q,hq,hs⟩ := mv_source_code_l B M φ hφ
  have read (x : M.native_l.Domain) :
      P.denote ρ x.val ↔ Formula.satisfies ⟨Fin.cases x (fun _ => a),fun _ => a⟩ φ :=
    (UnarySchema.read_open ψ hψ ρ x.val).trans
      (rr_rel_sat_l B.pair_l M.spec.2.1 φ hφ ⟨Fin.cases x (fun _ => a),fun _ => a⟩
        (ρ.push x.val) (.bound 1) (.bound 2) t rfl rfl (Fin.cases rfl (fun _ => rfl)))
  refine ⟨A,⟨q,a.val,hq,a.property,fun x => (hA x).trans (and_congr_right fun hx => ?_)⟩,
    fun x => (hA x.val).trans ((and_iff_right x.property).trans (read x))⟩
  exact (read ⟨x,hx⟩).trans (hs a (Fin.cases ⟨x,hx⟩ (fun _ => a))).symm

/-- 二元原公式的定义在背景中给出实际的有序对关系。 -/
theorem mv_define_rel_l (B : Mv_bg_m.{u}) (M : B.world_m) (a : M.native_l.Domain)
    (φ : Formula 1 3) (hφ : φ.FreeClosed) :
    ∃ R, M.defines_rel_d B.omega R ∧ ∀ x y : M.native_l.Domain,
      B.model.PairMember B.pair_l x.val y.val R ↔
        Formula.satisfies ⟨Fin.cases x (Fin.cases y (fun _ => a)),fun _ => a⟩ φ := by
  let ρ : Env B.model 3 := ⟨fun i => [M.carrier,M.rel,a.val].get i,fun _ => a.val⟩
  let t : Fin 3 → Term 5 := Fin.cases (.bound 1) (Fin.cases .newest (fun _ => .bound 4))
  let ψ := rr_rel_m kpair_convention_l φ (.bound 2) (.bound 3) t
  have hψ : ψ.FreeClosed :=
    rr_rel_closed_l _ φ hφ _ _ _ rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let P : BinarySchema 3 := {code := closedₛ[hψ] ψ}
  obtain_dep ⟨_,R,r,hr⟩ := smdl_exists_l B.pair_l B.zf P ρ M.spec.2.1
  obtain_dep ⟨q,hq,hs⟩ := mv_source_code_l B M φ hφ
  have read (x y : M.native_l.Domain) : P.denote ρ x.val y.val ↔
      Formula.satisfies ⟨Fin.cases x (Fin.cases y (fun _ => a)),fun _ => a⟩ φ :=
    (BinarySchema.read_open ψ hψ ρ x.val y.val).trans
      (rr_rel_sat_l B.pair_l M.spec.2.1 φ hφ ⟨Fin.cases x (Fin.cases y (fun _ => a)),fun _ => a⟩
        ((ρ.push x.val).push y.val) (.bound 2) (.bound 3) t rfl rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))
  refine ⟨R,⟨r.2.2.1,q,a.val,hq,a.property,fun x y => (hr x y).trans
    (and_congr_right fun hx => and_congr_right fun hy => ?_)⟩,
    fun x y => (hr x.val y.val).trans ((and_iff_right x.property).trans ((and_iff_right y.property).trans (read x y)))⟩
  exact (read ⟨x,hx⟩ ⟨y,hy⟩).trans (hs a (Fin.cases ⟨x,hx⟩ (Fin.cases ⟨y,hy⟩ (fun _ => a)))).symm

end YesMetaZFC.SetTheory.Multiverse
