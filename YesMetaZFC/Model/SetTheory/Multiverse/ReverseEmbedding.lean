import YesMetaZFC.Model.SetTheory.Multiverse.DefinedClasses
import YesMetaZFC.Model.SetTheory.Embedding.Theory
import YesMetaZFC.Model.SetTheory.Internal.RealTrace

/-! # 反向初等嵌入

把可定义嵌入和目标隶属关系分离成观察者内的实际图。沿嵌入回拉目标的
自然数迹，使两个世界的标准系统相同，再固定参数求同构。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.SmallGraph FirstOrderSemantics
universe u v

theorem gh_pe_num_l {M : Structure.{u}} {N : Structure.{v}} {e : M.Domain → N.Domain}
    (he : Pe_d e) {x : M.Domain} (n : Nat) : Num_d n x ↔ Num_d n (e x) := by
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  exact (num_sat_l n ρ .newest).symm.trans ((he (num_m n .newest) (num_closed_l n _ rfl) ρ).trans
    (num_sat_l n (image_env_l e ρ) .newest))

theorem gh_trace_at_l {M : Structure.{u}} (E : Extensional M) {n : Nat} {k a : M.Domain}
    (nk : Num_d n k) : Mv_trace_d a n ↔ M.mem k a :=
  ⟨fun ⟨_,nt,ta⟩ => num_unique_l E nt nk ▸ ta,fun h => ⟨k,nk,h⟩⟩

theorem gh_sg_embedding_target_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (K : (gh_sg_m hw).world_m) (φ a j : SG_set.{u}) (h : (gh_sg_m hw).embedding_d M K φ a j) :
    ∃ i y, K.iso_map_d M i ∧ (gh_sg_m hw).model.PairMember (gh_sg_m hw).pair_l a y j ∧
      (gh_sg_m hw).model.PairMember (gh_sg_m hw).pair_l y a i := by
  let B := gh_sg_m hw
  let I := B.pair_l
  obtain_dep ⟨hA,hR,hφ,ha,map,row⟩ := h
  obtain_dep ⟨cM,Ms,Mc⟩ := gh_family_code_l M hM
  have MZ := B.models_l cM
  have KZ := map.native_models_l B.zf hw M.spec K.spec MZ
  have cK := gh_zfc_wf_l SG_set.mem_wf K KZ
  have ⟨_,Ks,Kc⟩ := gh_family_code_l K (gh_sg_realizes_closed_l hw cM hM hA hR cK).1
  let MP := ZF.modelsKP (ZFC.models_zf_l MZ)
  let KP₁ := ZF.modelsKP (ZFC.models_zf_l KZ)
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l MZ)
  obtain ⟨κ,hκ⟩ := ZF.exists_omega (ZFC.models_zf_l KZ)
  obtain_dep ⟨f,pe,hf⟩ := map.project_l I B.zf hw M.spec K.spec
  have fm (x y : M.native_l.Domain) : M.native_l.mem x y ↔ K.native_l.mem (f x) (f y) :=
    map.relation_l I B.zf hw M.spec K.spec (hf x) (hf y)
  have cover (x : K.native_l.Domain) : B.model.mem x.val M.carrier := by
    obtain_dep ⟨_,_,_,_,read⟩ := hA
    exact ((read x.val).mp x.property).1
  have hJ : M.defines_rel_d w j := by
    refine_pack ⟨map.1.1.1.1,φ,a,hφ,ha,fun x y => ?_⟩
    constructor
    · intro p
      have hx := map.1.1.input_mem_of_pairMember p
      have hy := cover ⟨y,map.1.1.output_mem_of_pairMember p⟩
      exact ⟨hx,hy,(row x y hx hy).mp p⟩
    · exact fun ⟨hx,hy,p⟩ => (row x y hx hy).mpr p
  let V := B.inside_l M cM ω hω
  obtain_dep ⟨A,AZ,_,tr,sm,e,ei,eo,em⟩ := GhTruth.gh_countable_copy_l V MZ Ms Mc
  obtain_dep ⟨_,J,_,jV⟩ := gh_sg_def_rel_l hw MZ.1 hJ A e eo em A.spec.2.1
  obtain_dep ⟨_,R,_,rV⟩ := gh_sg_def_rel_l hw MZ.1 hR A e eo em A.spec.2.1
  have system (P : Nat → Prop) : Mv_ssy_d M.native_l P ↔ Mv_ssy_d K.native_l P := by
    refine ⟨fun ⟨x,hx⟩ => ⟨f x,fun n => ?_⟩,?_⟩
    · obtain_dep ⟨t,nt⟩ := num_exists_l MP n
      exact (gh_trace_at_l KZ.1 ((gh_pe_num_l pe n).mp nt)).trans
        ((fm t x).symm.trans ((gh_trace_at_l MZ.1 nt).symm.trans (hx n)))
    · rintro ⟨x,hx⟩
      obtain_dep ⟨b,hb⟩ := eo ⟨x.val,cover x⟩
      let ρ : Env V.model 4 := ⟨fun i => [J,R,b.val,A.carrier].get i,fun _ => b.val⟩
      let ψ : UnarySchema 4 := {
        code := closedₛ Formula.existsMem (.bound 4) (.conj
          (Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 4) (.bound 3))) }
      obtain_dep ⟨s,hs⟩ := ZF.separation_exists_d V.zf ψ ρ V.omega
      have read u : ψ.denote ρ u ↔ ∃ y, V.model.mem y A.carrier ∧
          V.model.PairMember V.pair_l u y J ∧ V.model.PairMember V.pair_l y b.val R := by
        simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
          Formula.satisfies_orderedPairMem_iff V.pair_l]
        rfl
      have pull (u : A.native_l.Domain) : ψ.denote ρ u.val ↔ K.native_l.mem (f (e u)) x := by
        have bx : (e b).val = x.val := congrArg (fun p : M.native_l.Domain => p.val) hb
        constructor
        · intro hy
          obtain_dep ⟨a,ha,jy,ry⟩ := (read _).mp hy
          let y : A.native_l.Domain := ⟨a,ha⟩
          have jy := (jV u y u.property y.property).mp jy
          have eq := map.1.1.1.2 _ _ _ (hf (e u)) jy
          change B.model.PairMember I (f (e u)).val x.val K.rel
          rw [eq,← bx]
          exact (rV y b y.property b.property).mp ry
        · intro hx
          obtain_dep ⟨y,hy⟩ := eo ⟨(f (e u)).val,cover (f (e u))⟩
          have eq : (e y).val = (f (e u)).val := congrArg (fun p : M.native_l.Domain => p.val) hy
          change B.model.PairMember I (f (e u)).val x.val K.rel at hx
          exact (read _).mpr ⟨y.val,y.property,(jV u y u.property y.property).mpr (eq.symm ▸ hf (e u)),
            (rV y b y.property b.property).mpr (eq.symm ▸ bx.symm ▸ hx)⟩
      refine ⟨s,fun n => ?_⟩
      obtain_dep ⟨u,nu⟩ := num_exists_l (ZF.modelsKP (ZFC.models_zf_l AZ)) n
      let η : Env A.native_l 1 := ⟨fun _ => u,fun _ => u⟩
      have inj : Function.Injective (Subtype.val : A.native_l.Domain → V.model.Domain) :=
        fun _ _ eq => Subtype.ext eq
      let incl : A.native_l.Domain → V.model.Domain := Subtype.val
      have nV : Num_d (M := V.model) n u.val := (num0_sat_l V.zf.1 n (image_env_l incl η) .newest).mp
        ((delta0_image_l incl inj (smem_full_l V.pair_l sm tr) (num0_delta_l n .newest) η).mp
          ((num0_sat_l AZ.1 n η .newest).mpr nu))
      have nM : Num_d n (e u) := (num_sat_l n (image_env_l e η) .newest).mp
        ((formula_image_l e eo em (num_m n .newest) η).mp ((num_sat_l n η .newest).mpr nu))
      have nK := (gh_pe_num_l pe n).mp nM
      exact (gh_trace_at_l MZ.1 nV).trans ((hs u.val).trans
        ((and_iff_right (num_mem_l V.zf.1 hω nV)).trans ((pull u).trans
          ((gh_trace_at_l KZ.1 nK).symm.trans (hx n)))))
  obtain_dep ⟨m,hm⟩ := Mc
  obtain_dep ⟨k,hk⟩ := Kc
  let a₀ : M.native_l.Domain := ⟨a,ha⟩
  have agree := GhTruth.gh_pe_point_l MZ.1 KZ.1 pe a₀
  obtain_dep ⟨g,⟨gi,go⟩,gm,ga⟩ := gh_pointed_iso_l KP₁ MP hκ hω Ks Ms
    (fun P => (system P).symm) k m hk hm [(f a₀,a₀)] agree.symm_l
  obtain_dep ⟨i,bi,read⟩ := gh_sg_bij_l hw (X := K.carrier) (Y := M.carrier) g gi go
  refine ⟨i,(f a₀).val,⟨bi,?_⟩,hf a₀,(read _ _).mpr ?_⟩
  · intro x y p q hx hy
    obtain ⟨s,rfl,rfl⟩ := (read x p).mp hx
    obtain ⟨t,rfl,rfl⟩ := (read y q).mp hy
    exact gm s t
  · exact ⟨f a₀,rfl,congrArg (fun x : M.native_l.Domain => x.val) (ga _ List.mem_cons_self)⟩

theorem gh_sg_reverse_embedding_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (hM : Gh_family_d (gh_sg_m hw) M.code)
    (K : (gh_sg_m hw).world_m) (φ a j : SG_set.{u}) (h : (gh_sg_m hw).embedding_d M K φ a j) :
    (gh_sg_m hw).predecessor_d (Gh_family_d (gh_sg_m hw)) M φ a := by
  obtain_dep ⟨i,y,k,hj,hi⟩ := gh_sg_embedding_target_l hw M hM K φ a j h
  exact_pack ⟨M,K,a,j,i,y,hM,h,k,hj,hi⟩

end YesMetaZFC.SetTheory.Multiverse
