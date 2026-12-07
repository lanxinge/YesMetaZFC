import YesMetaZFC.SetTheory.Pmax.Closure.SimultaneousRaw
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 完整跨行代表族的逐点真值与见证选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private noncomputable def cl_common_eval_m {d n m} (φ : Formula 1 (n+m)) (Y s : Term d)
    (f : Fin n → Term d) (a : Fin m → Term d) : Formula 1 d :=
  let v : Fin n → Term (d+n) := fun i => .bound ⟨i.val,by omega⟩
  let lift := rt_lift_m n
  rt_bexists_m n Y <| .conj (rb_conj_m (fun i => rd_entry0_m (lift s) (v i) (lift (f i))))
    (lr_rel_m φ (lift Y) (Fin.addCases v (fun i => lift (a i))))

private theorem cl_common_eval_delta_l {d n m} (φ : Formula 1 (n+m)) (Y s : Term d)
    (f : Fin n → Term d) (a : Fin m → Term d) : (cl_common_eval_m φ Y s f a).IsDelta0 := by
  have conj {k : Nat} (g : Fin k → Formula 1 (d+n)) (hg : ∀ j, (g j).IsDelta0) : (rb_conj_m g).IsDelta0 := by
    induction k with
    | zero => exact .truth
    | succ k ih => exact .conj (hg 0) (ih (fun i => g i.succ) (fun i => hg i.succ))
  exact rt_bexists_delta_l Y (.conj (conj _ (fun _ => rd_entry0_delta_l ..)) (lr_rel_delta_l ..))

private theorem cl_common_eval_closed_l {d n m} (φ : Formula 1 (n+m)) (closed : φ.FreeClosed) (Y s : Term d)
    (f : Fin n → Term d) (a : Fin m → Term d) (hy : Y.freeSupport = []) (hs : s.freeSupport = [])
    (hf : ∀ i, (f i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = []) : (cl_common_eval_m φ Y s f a).FreeClosed := by
  apply rt_bexists_closed_l _ _ hy
  have lift (t : Term d) (ht : t.freeSupport = []) : (rt_lift_m n t).freeSupport = [] := by simpa [rt_lift_m] using ht
  exact ⟨(rb_conj_closed_l _).mpr (fun i => rd_entry0_m_freeClosed _ _ _ (lift _ hs) rfl (lift _ (hf i))),
    lr_rel_closed_l φ closed _ _ (lift _ hy) (Fin.addCases
      (fun i => by simp only [Fin.addCases_left]; rfl)
      (fun i => by simpa only [Fin.addCases_right] using lift _ (ha i)))⟩

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 各点的赋值用同一批实际函数读取。只有公式的量词被限制在旧行中。 -/
noncomputable def Cl_point_truth_d {Y R : M.Domain} (ne : ∃ y, M.mem y Y) {n m}
    (φ : Formula 1 (n+m)) (f : Fin n → M.Domain) (a : Fin m → (smdl_structure_l I (R := R) ne).Domain)
    (s : M.Domain) : Prop :=
  let L := smdl_structure_l I (R := R) ne
  ∃ v : Fin n → L.Domain, (∀ i, Rd_entry_d s (v i).val (f i)) ∧
    ∀ g, Formula.satisfies (⟨Fin.addCases v a,g⟩ : Env L (n+m)) φ

private theorem cl_common_eval_sat_l {d n m} {Y R c : M.Domain} (src : Smem_d I c Y R)
    (tr : M.TransitiveSet Y) (φ : Formula 1 (n+m)) (closed : φ.FreeClosed) (ρ : Env M d)
    (L s : Term d) (f : Fin n → Term d) (a : Fin m → Term d) (hl : L.eval ρ = Y)
    (u : Fin m → (smdl_structure_l I (R := R) src.1.2.1).Domain) (ua : ∀ i, (a i).eval ρ = (u i).val) :
    Formula.satisfies ρ (cl_common_eval_m φ L s f a) ↔
      Cl_point_truth_d Z src.1.2.1 φ (fun i => (f i).eval ρ) u (s.eval ρ) := by
  simp only [cl_common_eval_m,rt_bexists_sat_l,hl]
  let N := smdl_structure_l I (R := R) src.1.2.1
  have read (v : Fin n → M.Domain) (i : Fin n) :
      (Term.bound ⟨i.val,by omega⟩ : Term (d+n)).eval (rt_push_d ρ n v) = v i := rt_push_new_l ρ v i
  have truth (v : Fin n → M.Domain) (hy : ∀ i, M.mem (v i) Y) (g : Nat → N.Domain) :
      Formula.satisfies (rt_push_d ρ n v)
        (lr_rel_m φ (rt_lift_m n L) (Fin.addCases (fun i : Fin n => Term.bound ⟨i.val,by omega⟩)
          (fun i => rt_lift_m n (a i)))) ↔
      Formula.satisfies (⟨Fin.addCases (fun i => ⟨v i,hy i⟩) u,g⟩ : Env N (n+m)) φ :=
    lr_rel_decode_l I src.1 src.2 tr φ closed _ _ _ _ ((rt_lift_eval_l ρ v L).trans hl)
      (Fin.addCases (fun i => by
        simp only [Fin.addCases_left]
        have e := Fin.addCases_left (motive := fun _ => N.Domain) (left := fun j : Fin n => ⟨v j,hy j⟩) (right := u) i
        exact (read v i).trans (congrArg (fun x : N.Domain => x.val) e).symm)
        (fun i => by
          simp only [Fin.addCases_right,rt_lift_eval_l]
          have e := Fin.addCases_right (motive := fun _ => N.Domain) (left := fun j : Fin n => ⟨v j,hy j⟩) (right := u) i
          exact (ua i).trans (congrArg (fun x : N.Domain => x.val) e).symm))
  constructor
  · rintro ⟨v,hy,h⟩
    obtain_dep ⟨edge,tf⟩ := (Formula.satisfies_conj_iff ..).mp h
    refine ⟨fun i => ⟨v i,hy i⟩,fun i => ?_,fun g => (truth v hy g).mp tf⟩
    simpa only [rd_entry0_sat_l Z.1,rt_lift_eval_l,read] using (rb_conj_sat_l ..).mp edge i
  · rintro ⟨v,hv,tf⟩
    let w : Fin n → M.Domain := fun i => (v i).val
    obtain_dep ⟨x,xY⟩ := src.1.2.1
    refine ⟨w,fun i => (v i).property,(Formula.satisfies_conj_iff ..).mpr
      ⟨(rb_conj_sat_l ..).mpr (fun i => ?_),(truth w (fun i => (v i).property) (fun _ => ⟨x,xY⟩)).mpr (tf _)⟩⟩
    simpa only [rd_entry0_sat_l Z.1,rt_lift_eval_l,read] using hv i

/-- 有限批代表与原载体同处一个工作行时，有界分离产生精确的逐点真值集。 -/
theorem cl_common_truth_inside_l {ω δ Y R c W S d κ J Q : M.Domain}
    (src : Smem_d I c Y R) (tr : M.TransitiveSet Y) (work : Co_row_d Z ω d W S κ J Q)
    (yW : M.mem Y W) (dW : M.mem δ W) {n m} (φ : Formula 1 (n+m)) (closed : φ.FreeClosed)
    (f : Fin n → M.Domain) (hf : ∀ i, M.mem (f i) W)
    (a : Fin m → (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    ∃ A, M.mem A W ∧ ∀ s, M.mem s A ↔ M.mem s δ ∧ Cl_point_truth_d Z src.1.2.1 φ f a s := by
  let ψ : Delta0UnarySchema (n+m+2) := {
    code := closedₛ[cl_common_eval_closed_l _ closed _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)] cl_common_eval_m φ (.bound 1) .newest (fun i => .bound ((i.castAdd m).succ.succ.succ))
      (fun i => .bound ((i.natAdd n).succ.succ.succ))
    delta0 := deltaₛ cl_common_eval_delta_l .. }
  let ρ : Env M (n+m+2) := ⟨Fin.cases Y (Fin.cases δ (Fin.addCases f (fun i => (a i).val))),fun _ => Y⟩
  have args : ∀ i, M.mem (ρ.bound i) W := Fin.cases yW (Fin.cases dW (Fin.addCases
    (fun i => by simpa only [ρ,Fin.cases_succ,Fin.addCases_left] using hf i)
    (fun i => by
      simpa only [ρ,Fin.cases_succ,Fin.addCases_right] using work.transitive Y yW _ (a i).property)))
  obtain_dep ⟨A,aW,read⟩ := il_delta_separate_l Z work.model work.transitive work.kp ψ ρ args dW
  refine ⟨A,aW,fun s => (read s).trans (and_congr_right fun _ => ?_)⟩
  apply (UnarySchema.read_open _ _ ρ s).trans
  have sat := cl_common_eval_sat_l Z src tr φ closed (ρ.push s) (.bound 1) .newest
    (fun i => .bound ((i.castAdd m).succ.succ.succ)) (fun i => .bound ((i.natAdd n).succ.succ.succ))
    rfl a (fun i => by
      change Fin.addCases f (fun j => (a j).val) (i.natAdd n) = (a i).val
      exact Fin.addCases_right i)
  have eq : (fun i : Fin n => (Term.bound ((i.castAdd m).succ.succ.succ) : Term (n+m+3)).eval (ρ.push s)) = f :=
    funext fun i => by
      change Fin.addCases f (fun j => (a j).val) (i.castAdd m) = f i
      exact Fin.addCases_left i
  exact eq ▸ sat

/-- 在较晚工作行选取旧行中的公式见证，所得整条函数仍以旧行为值域。 -/
theorem cl_common_witness_inside_l {ω δ Y R c W S d κ J Q B : M.Domain} (hw : M.IsOmega ω)
    (src : Smem_d I c Y R) (tr : M.TransitiveSet Y) (work : Co_row_d Z ω d W S κ J Q)
    (yW : M.mem Y W) (dW : M.mem δ W) (bW : M.mem B W) {n} (φ : Formula 1 (n+1)) (closed : φ.FreeClosed)
    (f : Fin n → M.Domain) (hf : ∀ i, M.mem (f i) W)
    (total : ∀ s, M.mem s δ → M.mem s B →
      ∃ x : (smdl_structure_l I (R := R) src.1.2.1).Domain,
        Cl_point_truth_d Z src.1.2.1 φ f (fun _ => x) s) :
    ∃ g, M.mem g W ∧ Fn0_d δ Y g ∧
      ∀ s (x : (smdl_structure_l I (R := R) src.1.2.1).Domain), M.mem s B → Rd_entry_d s x.val g →
        Cl_point_truth_d Z src.1.2.1 φ f (fun _ => x) s := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  obtain_dep ⟨z,zy⟩ := src.1.2.1
  let ψ : Delta0BinarySchema (n+3) := {
    code := closedₛ[⟨⟨⟨rfl,rfl⟩,cl_common_eval_closed_l _ closed _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl)⟩,
      ⟨⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩⟩] .disj (.conj (.mem (.bound 1) (.bound 3))
      (cl_common_eval_m φ (.bound 2) (.bound 1) (fun i => .bound i.succ.succ.succ.succ.succ) (fun _ => .newest)))
      (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq .newest (.bound 4)))
    delta0 := deltaₛ .disj (.conj (.mem ..) (cl_common_eval_delta_l ..)) (.conj (.neg (.mem ..)) (.atom ..)) }
  let ρ : Env M (n+3) := ⟨Fin.cases Y (Fin.cases B (Fin.cases z f)),fun _ => z⟩
  have sat s (x : N.Domain) : ψ.toBinarySchema.denote ρ s x.val ↔
      (M.mem s B ∧ Cl_point_truth_d Z src.1.2.1 φ f (fun _ => x) s) ∨ (¬ M.mem s B ∧ x.val = z) := by
    have read := cl_common_eval_sat_l Z src tr φ closed ((ρ.push s).push x.val) (.bound 2) (.bound 1)
      (fun i => .bound i.succ.succ.succ.succ.succ) (fun _ => .newest) rfl (fun _ => x) (fun _ => rfl)
    apply (BinarySchema.read_open _ _ ρ s x.val).trans
    apply (Formula.satisfies_disj_iff ..).trans
    apply (or_congr (Formula.satisfies_conj_iff ..)
      ((Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_neg_iff ..) Iff.rfl))).trans
    exact or_congr (and_congr Iff.rfl read)
      (and_congr Iff.rfl (Formula.satisfies_extensionalEq_iff_eq Z.1 ..))
  have args : ∀ i, M.mem (ρ.bound i) W := Fin.cases yW (Fin.cases bW (Fin.cases (work.transitive Y yW z zy) hf))
  obtain_dep ⟨g,gw,fn,read⟩ := sc_uniform_source_l Z hw work.transitive work.model work.theory ψ.toBinarySchema ψ.delta0
    ρ args dW yW (fun s sd => by
      by_cases sb : M.mem s B
      · obtain_dep ⟨x,hx⟩ := total s sd sb
        exact ⟨x.val,x.property,(sat s x).mpr (.inl ⟨sb,hx⟩)⟩
      · exact ⟨z,zy,(sat s ⟨z,zy⟩).mpr (.inr ⟨sb,rfl⟩)⟩)
  exact ⟨g,gw,fn,fun s x sb sx => (((sat s x).mp (read s x.val sx)).resolve_right (fun h => h.1 sb)).2⟩

/-- 原行表的有限覆盖保留工作行的原理论，因而同一行可做分离和见证选择。 -/
noncomputable def Cl_work_cover_d (ω δ X : M.Domain) : Prop :=
  ∀ v : List M.Domain, (∀ x, x ∈ v → M.mem x X) → ∃ W d S J Q,
    M.MemberSubset W X ∧ (∀ x, x ∈ v → M.mem x W) ∧ Co_row_d Z ω d W S δ J Q

theorem cl_work_cover_chain_l (CM : M.Models ZFC) {ω Ω z δ a E F N J X : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) :
    Cl_work_cover_d (ZFC.models_zf_l CM) ω δ X := by
  intro v hv
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨j,W,jw,jW,own⟩ := cl_chain_finite_row_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) ⟨i,iw⟩
    h.models.1 h.models.2 h.union (fun _ _ _ _ => Cl_limit_row_table_d.nested_l CM h) v hv
  obtain_dep ⟨V,jV⟩ := (h.ideals.2 j).mp jw
  obtain_dep ⟨d,S,Q,row,_⟩ := h.theory j W V jW jV
  exact_pack ⟨W,d,S,V,Q,fun x xW => (h.union x).mpr ⟨j,jw,W,jW,xW⟩,own,row⟩

/-- 精确真值集属于原模型并。 -/
theorem cl_common_truth_l {ω δ X Y R c : M.Domain} (cover : Cl_work_cover_d Z ω δ X)
    (src : Smem_d I c Y R) (tr : M.TransitiveSet Y) (yX : M.mem Y X) (dX : M.mem δ X)
    {n m} (φ : Formula 1 (n+m)) (closed : φ.FreeClosed) (f : Fin n → M.Domain) (hf : ∀ i, M.mem (f i) X)
    (a : Fin m → (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    ∃ A, M.mem A X ∧ ∀ s, M.mem s A ↔ M.mem s δ ∧ Cl_point_truth_d Z src.1.2.1 φ f a s := by
  obtain_dep ⟨W,d,S,J,Q,sub,own,row⟩ := cover (Y::δ::List.ofFn f) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact yX
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dX
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hf i)
  obtain_dep ⟨A,aW,read⟩ := cl_common_truth_inside_l Z src tr row (own Y (by simp)) (own δ (by simp)) φ closed f
    (fun i => own (f i) (by simp)) a
  exact ⟨A,sub A aW,read⟩

theorem cl_common_witness_l {ω δ X Y R c B : M.Domain} (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X)
    (src : Smem_d I c Y R) (tr : M.TransitiveSet Y) (yX : M.mem Y X) (dX : M.mem δ X) (bX : M.mem B X)
    {n} (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) (f : Fin n → M.Domain) (hf : ∀ i, M.mem (f i) X)
    (total : ∀ s, M.mem s δ → M.mem s B →
      ∃ x : (smdl_structure_l I (R := R) src.1.2.1).Domain,
        Cl_point_truth_d Z src.1.2.1 φ f (fun _ => x) s) :
    ∃ g, M.mem g X ∧ Fn0_d δ Y g ∧
      ∀ s (x : (smdl_structure_l I (R := R) src.1.2.1).Domain), M.mem s B → Rd_entry_d s x.val g →
        Cl_point_truth_d Z src.1.2.1 φ f (fun _ => x) s := by
  obtain_dep ⟨W,d,S,J,Q,sub,own,row⟩ := cover (Y::δ::B::List.ofFn f) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact yX
    rcases List.mem_cons.mp hx with rfl | hx
    · exact dX
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bX
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hf i)
  obtain_dep ⟨g,gW,fg,read⟩ := cl_common_witness_inside_l Z hw src tr row (own Y (by simp)) (own δ (by simp))
    (own B (by simp)) φ closed f (fun i => own (f i) (by simp)) total
  exact ⟨g,sub g gW,fg,read⟩

end YesMetaZFC.SetTheory.Pmax
