import YesMetaZFC.SetTheory.Pmax.Closure.StageRoot
import YesMetaZFC.Model.SetTheory.Embedding.Reflect

/-! # 同一实际行的理想理论在传递工作模型中原样回读 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 成员满嵌入在档案所给的行载体上诱导满同构。内部行的 KP、理想和正规性从同一行回读。 -/
theorem cl_ideal_row_pull_l (K : M.Models KP) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a v, M.mem v (e a) ↔ ∃ b, W.mem b a ∧ e b = v)
    {δ Y J c R : W.Domain} (src : Smem_d (kp_pair_l k) c Y R)
    (row : Cl_ideal_row_d K (e δ) (e Y) (e J)) : Cl_ideal_row_d k δ Y J := by
  obtain_dep ⟨d,S,tr,dst,kp,δ',J',dδ,dJ,ideal,normal⟩ := row
  have src' := image_smem_l e ei full k K src
  obtain ⟨_,rfl⟩ := smem_unique_l (kp_pair_l K) K.1 dst src'
  let L := smdl_structure_l (kp_pair_l k) (R := R) src.1.2.1
  let N := smdl_structure_l (kp_pair_l K) (R := e R) dst.1.2.1
  obtain_dep ⟨f,fi,fs,fe,fr⟩ := image_smdl_iso_l e ei full k K src.1
  have kpL : L.Models KP := by
    refine ⟨⟨fun a b eq => fi (kp.1.eq_of_same_members (f a) (f b) (fun y => ?_))⟩,?_⟩
    · obtain ⟨x,rfl⟩ := fs y
      exact (fr x a).symm.trans ((eq x).trans (fr x b))
    · intro φ hp
      rw [Structure.satisfiesSentence_iff]
      intro g
      let ρ : Env L 0 := ⟨Fin.elim0,g⟩
      exact (formula_image_l f fs fr φ.formula ρ).mpr
        ((Formula.closed_env_l _ φ.freeClosed (funext fun i => Fin.elim0 i)).mp
          ((Structure.satisfiesSentence_iff N φ).mp (kp.2 φ hp) (image_env_l f ρ).free))
  have mt {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have ty : W.TransitiveSet Y := fun a aY b ba => mt.mp (tr (e a) (mt.mpr aY) (e b) (mt.mpr ba))
  obtain ⟨δ₀,eqδ⟩ := fs δ'
  obtain ⟨J₀,eqJ⟩ := fs J'
  have hδ : δ₀.val = δ := ei ((fe δ₀).symm.trans ((congrArg Subtype.val eqδ).trans dδ))
  have hJ : J₀.val = J := ei ((fe J₀).symm.trans ((congrArg Subtype.val eqJ).trans dJ))
  let ρ : Env L 2 := ⟨Fin.cases δ₀ (fun _ => J₀),fun _ => δ₀⟩
  have hi : Id_ideal_d (f δ₀) (f J₀) := eqδ.symm ▸ eqJ.symm ▸ ideal
  have hn : Id_normal_d (f δ₀) (f J₀) := eqδ.symm ▸ eqJ.symm ▸ normal
  exact_pack ⟨c,R,ty,src,kpL,δ₀,J₀,hδ,hJ,
    (id_ideal_sat_l ρ (.bound 0) (.bound 1)).mp
      ((formula_image_l f fs fr _ ρ).mpr ((id_ideal_sat_l (image_env_l f ρ) (.bound 0) (.bound 1)).mpr hi)),
    (id_normal_sat_l kpL.1 ρ (.bound 0) (.bound 1)).mp
      ((formula_image_l f fs fr _ ρ).mpr ((id_normal_sat_l kp.1 (image_env_l f ρ) (.bound 0) (.bound 1)).mpr hn))⟩

/-- 行表的原生有界链接提供载体包含和精确理想迹。直接在该行表上形成共同正规超滤子。 -/
theorem Cl_countable_rows_native_d.seed_l (K : M.Models KP) (sep : Sep_schema_d M)
    {ω z δ a E F N J X i Y L p : M.Domain} (hw : M.IsOmega ω)
    (rows : Cl_countable_rows_native_d K ω z δ a E F N J X)
    (theory : ∀ j W U, Rd_entry_d j W N → Rd_entry_d j U J → Cl_ideal_row_d K δ W U)
    (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) (py : M.mem p Y) (pos : Id_pos_d δ L p) :
    ∃ V U, (∀ A, M.mem A V ↔ ∃ j T, Rd_entry_d j T J ∧ M.mem A T) ∧
      M.mem p U ∧ M.MemberSubset U X ∧ FilterZF.Sf_ultra_d X δ U ∧ Cl_normal_d X δ U ∧
      ∀ j T A, Rd_entry_d j T J → M.mem A T → ¬ M.mem A U := by
  obtain_dep ⟨_,_,nf,nd,jf,jd,_,link,union⟩ := rows.1
  obtain ⟨f,inj⟩ := rows.2
  apply cl_chain_seed_ultra_l K sep hw ⟨f,(co_inj0_iff_l K).mp inj⟩ (hw.isOrdinal K)
    nf nd jf jd union ?_ theory ?_ iy il py pos
  · intro i j Y W ij iy jw
    obtain ⟨L,il⟩ := (jd i).mp ((nd i).mpr ⟨Y,iy⟩)
    obtain ⟨T,jt⟩ := (jd j).mp ((nd j).mpr ⟨W,jw⟩)
    obtain_dep ⟨_,_,tw,_,_,_⟩ := rows.root_fields_l K jw
    exact tw Y (link i j Y W L T ij iy il jw jt).1
  · intro i j Y L T ij iy il jt A ay
    obtain ⟨W,jw⟩ := (nd j).mp ((jd j).mpr ⟨T,jt⟩)
    have tr := (link i j Y W L T ij iy il jw jt).2.1
    exact ⟨fun aL => (tr.1 A aL).2,fun aT => tr.2 A ay aT⟩

/-- 内部行表从原档案读出成员模型。背景恢复的行理论通过该成员模型的满同构回到工作条件。 -/
theorem Cl_row_core_d.ideal_source_l (CM : M.Models ZFC) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a v, M.mem v (e a) ↔ ∃ b, W.mem b a ∧ e b = v)
    {ω z δ a E F N J X : W.Domain} {Ω : M.Domain}
    (h : Cl_row_core_d CM (e ω) Ω (e z) (e δ) (e a) (e E) (e F) (e N) (e J) (e X))
    (rows : Cl_countable_rows_native_d k ω z δ a E F N J X) :
    ∀ i Y U, Rd_entry_d i Y N → Rd_entry_d i U J → Cl_ideal_row_d k δ Y U := by
  let K := ZF.modelsKP (ZFC.models_zf_l CM)
  intro i Y U iy iu
  have entry := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  obtain_dep ⟨c,R,_,src,_,_⟩ := rows.root_fields_l k iy
  obtain_dep ⟨c',R',_,row,_⟩ := h.theory (e i) (e Y) (e U) ((entry i Y N).mp iy) ((entry i U J).mp iu)
  exact cl_ideal_row_pull_l K k e ei full src
    ⟨c',R',row.transitive,row.model,row.kp,⟨e δ,row.kappa_mem⟩,⟨e U,row.ideal_mem⟩,rfl,rfl,row.ideal,row.normal⟩

end YesMetaZFC.SetTheory.Pmax
