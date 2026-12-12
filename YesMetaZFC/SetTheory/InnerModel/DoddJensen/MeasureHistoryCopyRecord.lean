import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopySyntax

/-! # 复制记录的前缀与唯一性

规范代表与极限投影使下一张图单值。任意两份记录若有分歧，取其最早分歧
阶段，与已相同的前缀比较即可排除该分歧。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_copy_record_d.restrict_l (k : M.Models KP)
    {α β Q₀ G₀ K₀ U₀ Q G K U init J J' : M.Domain}
    (r : Dj_copy_record_d k α Q₀ G₀ K₀ U₀ Q G K U init J) (ob : M.IsOrdinal β)
    (sub : M.MemberSubset β α) (h : Dj_restr_d J β J') :
    Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J' := by
  have up {i f} (hf : Rd_entry_d i f J') := ((h.2 i f).mp hf).2
  obtain_dep ⟨⟨fn,dom,stage,sq,crit⟩,root,succ,lim⟩ := r
  refine ⟨⟨h.function_l k fn,h.domain_l k dom sub,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i f c X A R d Y B S hf
    balance [stage, up]
  · intro i j f g p q hf hg
    balance [sq, up]
  · intro i f a b hf
    balance [crit, up]
  · intro i f hf
    exact root i f (up hf)
  · intro i j f g hf hg
    balance [succ, up]
  · intro i f hf oi
    have hi := ((h.2 i f).mp hf).1
    obtain_dep ⟨C,P₀,P,hC,p₀,p₁,copy⟩ := lim i f (up hf) oi
    exact ⟨C,P₀,P,⟨hC.1,fun j g => (hC.2 j g).trans (and_congr_right fun hj =>
      ((h.2 j g).trans (and_iff_right (ob.transitive i hi j hj))).symm)⟩,p₀,p₁,copy⟩

/-- 固定定义域时，用大历史或它的规范前缀读取复制记录得到同一条件。 -/
theorem dj_copy_record_prefix_iff_l (k : M.Models KP)
    {β L₀ Q₀ G₀ K₀ U₀ L Q G K U l₀ q₀ g₀ k₀ u₀ l q g a u init J : M.Domain}
    (ob : M.IsOrdinal β) (p₀ : Dj_prefix_d β L₀ Q₀ G₀ K₀ U₀ l₀ q₀ g₀ k₀ u₀)
    (p : Dj_prefix_d β L Q G K U l q g a u)
    (m₀ : M.IsDomainOf (kp_pair_l k) L₀ G₀) (m : M.IsDomainOf (kp_pair_l k) L G) :
    Dj_copy_record_d k β q₀ g₀ k₀ u₀ q g a u init J ↔ Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J := by
  have val {F F' i x} (h : Dj_restr_d F β F') (hi : M.mem i β) : Rd_entry_d i x F' ↔ Rd_entry_d i x F :=
    (h.2 i x).trans (and_iff_right hi)
  have edge {L Q G K U l q g a u i j f} (h : Dj_prefix_d β L Q G K U l q g a u)
      (hm : M.IsDomainOf (kp_pair_l k) L G) (hi : M.mem i β) (hj : M.mem j β) : It_map_d g i j f ↔ It_map_d G i j f :=
    (h.map_l k hm).trans ((and_iff_right hi).trans (and_iff_right hj))
  have step {i j f g'} (hi : M.mem i β) (hj : M.mem j β) :
      Dj_copy_step_d q₀ k₀ u₀ q a u i j f g' ↔ Dj_copy_step_d Q₀ K₀ U₀ Q K U i j f g' := by
    simp only [Dj_copy_step_d,p₀.at_iff_l hi,p.at_iff_l hi,val p₀.2.2.1 hj,val p.2.2.1 hj]
  have legs {L Q G K U l q g a u j P} (h : Dj_prefix_d β L Q G K U l q g a u)
      (hm : M.IsDomainOf (kp_pair_l k) L G) (hj : M.mem j β) : Dj_copy_legs_d j g P ↔ Dj_copy_legs_d j G P :=
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun f =>
      iff_congr Iff.rfl (and_congr_right fun hi => edge h hm (ob.transitive j hj i hi) hj)
  have limit {i f} (hi : M.mem i β) : Dj_copy_limit_d i g₀ g J f ↔ Dj_copy_limit_d i G₀ G J f := by
    simp only [Dj_copy_limit_d,legs p₀ m₀ hi,legs p m hi]
  have check : Dj_copy_check_d k β q₀ g₀ k₀ q g a J ↔ Dj_copy_check_d k β Q₀ G₀ K₀ Q G K J := by
    refine and_congr_right fun _ => and_congr_right fun dom => ?_
    have inside {i f} (hf : Rd_entry_d i f J) := (dom i).mpr ⟨f,hf⟩
    refine and_congr ?_ (and_congr ?_ ?_)
    · refine forall_congr' fun i => forall_congr' fun f => forall_congr' fun c => forall_congr' fun X =>
        forall_congr' fun A => forall_congr' fun R => forall_congr' fun d => forall_congr' fun Y =>
        forall_congr' fun B => forall_congr' fun S => forall_congr' fun hf => ?_
      exact imp_congr (val p₀.2.2.1 (inside hf)) (imp_congr (val p.2.2.1 (inside hf)) Iff.rfl)
    · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun f => forall_congr' fun g' =>
        forall_congr' fun p' => forall_congr' fun q' => forall_congr' fun hf => forall_congr' fun hg => ?_
      exact imp_congr (edge p₀ m₀ (inside hf) (inside hg)) (imp_congr (edge p m (inside hf) (inside hg)) Iff.rfl)
    · refine forall_congr' fun i => forall_congr' fun f => forall_congr' fun x => forall_congr' fun y => forall_congr' fun hf => ?_
      exact imp_congr (val p₀.2.2.2.2.1 (inside hf)) (imp_congr (val p.2.2.2.2.1 (inside hf)) Iff.rfl)
  refine ⟨?_,?_⟩
  · intro h
    have inside {i f} (hf : Rd_entry_d i f J) := (h.1.2.1 i).mpr ⟨f,hf⟩
    exact ⟨check.mp h.1,h.2.1,fun i j f g hf hg pre =>
      (step (inside hf) (inside hg)).mp (h.2.2.1 i j f g hf hg pre),
      fun i f hf oi => (limit (inside hf)).mp (h.2.2.2 i f hf oi)⟩
  · intro h
    have inside {i f} (hf : Rd_entry_d i f J) := (h.1.2.1 i).mpr ⟨f,hf⟩
    exact ⟨check.mpr h.1,h.2.1,fun i j f g hf hg pre =>
      (step (inside hf) (inside hg)).mpr (h.2.2.1 i j f g hf hg pre),
      fun i f hf oi => (limit (inside hf)).mpr (h.2.2.2 i f hf oi)⟩

variable (e : Extensional M) in
private set_predicate Dj_copy_row_eq_d / dj_copy_row_eq_m (J J' i) in M using e :=
  ⟪∀ f, rd_entry0_sat_l(i,f,J) ↔ rd_entry0_sat_l(i,f,J')⟫

theorem Dj_copy_record_d.unique_l (Z : M.Models ZF)
    {D₀ X₀ V₀ D X V α L₀ Q₀ G₀ K₀ U₀ L Q G K U β init J J' : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) D₀ X₀ V₀ α L₀ Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U) (ob : M.IsOrdinal β)
    (r : Dj_copy_record_d (ZF.modelsKP Z) β Q₀ G₀ K₀ U₀ Q G K U init J)
    (r' : Dj_copy_record_d (ZF.modelsKP Z) β Q₀ G₀ K₀ U₀ Q G K U init J') : J = J' := by
  let k := ZF.modelsKP Z
  let φ : UnarySchema 2 := {code := closedₛ dj_copy_row_eq_m (.bound 1) (.bound 2) .newest}
  let ρ : Env M 2 := ⟨Fin.cases J (fun _ => J'),fun _ => J⟩
  have sat i : φ.denote ρ i ↔ Dj_copy_row_eq_d J J' i := by
    simp only [φ,schema_read,dj_copy_row_eq_sat_l Z.1]; rfl
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z φ.neg ρ β
  have bad i : M.mem i B ↔ M.mem i β ∧ ¬ Dj_copy_row_eq_d J J' i := by
    rw [sep,UnarySchema.denote_neg,sat]
  have all i (hi : M.mem i β) : Dj_copy_row_eq_d J J' i := by
    apply Classical.byContradiction
    intro failed
    obtain_dep ⟨j,hj,min⟩ := KP.mem_minimal_exists_d k ⟨i,(bad i).mpr ⟨hi,failed⟩⟩
    obtain ⟨hjβ,hbad⟩ := (bad j).mp hj
    have old i (hi : M.mem i j) : Dj_copy_row_eq_d J J' i := Classical.byContradiction fun ne =>
      min i ((bad i).mpr ⟨ob.transitive j hjβ i hi,ne⟩) hi
    obtain_dep ⟨f,jf⟩ := (r.1.2.1 j).mp hjβ
    obtain_dep ⟨g,jg⟩ := (r'.1.2.1 j).mp hjβ
    have eq : f = g := by
      rcases (ob.mem hjβ).classify k.1 with zero | ⟨i,_,pre⟩ | lim
      · exact (r.2.1 j f jf zero).trans (r'.2.1 j g jg zero).symm
      · obtain_dep ⟨p,ip⟩ := (r.1.2.1 i).mp (ob.transitive j hjβ i pre.predecessor_mem)
        exact Dj_copy_step_d.unique_l Z s t (r.2.2.1 i j p f ip jf pre)
          (r'.2.2.1 i j p g ((old i pre.predecessor_mem p).mp ip) jg pre)
      · exact (r.2.2.2 j f jf lim).same_l k (r'.2.2.2 j g jg lim) old
    exact hbad fun a => ⟨fun ja => r.1.1.2 j f a jf ja ▸ eq ▸ jg,
      fun ja => r'.1.1.2 j g a jg ja ▸ eq.symm ▸ jf⟩
  exact Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l k) Z.1 r.1.1.1 r'.1.1.1 fun i x =>
    ⟨fun ix => (all i ((r.1.2.1 i).mpr ⟨x,ix⟩) x).mp ix,fun ix => (all i ((r'.1.2.1 i).mpr ⟨x,ix⟩) x).mpr ix⟩

theorem Dj_copy_record_d.compare_prefix_l (Z : M.Models ZF)
    {D₀ X₀ V₀ D X V α L₀ Q₀ G₀ K₀ U₀ L Q G K U β γ init J J' : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) D₀ X₀ V₀ α L₀ Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U) (ob : M.IsOrdinal β) (sub : M.MemberSubset β γ)
    (r : Dj_copy_record_d (ZF.modelsKP Z) β Q₀ G₀ K₀ U₀ Q G K U init J)
    (r' : Dj_copy_record_d (ZF.modelsKP Z) γ Q₀ G₀ K₀ U₀ Q G K U init J') : Dj_restr_d J' β J := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨C,p⟩ := ZF.exists_restriction Z (kp_pair_l k) J' β
  have q := r'.restrict_l k ob sub p
  exact q.unique_l Z s t ob r ▸ p

end YesMetaZFC.SetTheory.InnerModel
