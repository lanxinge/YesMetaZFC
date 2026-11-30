import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericDiagram
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

/-! # 换码后的原图上合并全长泛型后继证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
private set_predicate Il_recode_filter_d / il_recode_filter_m (E H i U) in M using hE :=
  ⟪∃ k p c π g, KP.succ0_sat_l(i,k) ∧ rd_entry0_sat_l(k,p,E) ∧ kpair0_sat_l(p,c,π) ∧
    rd_entry0_sat_l(i,g,H) ∧ (∀ y, y ∈ U ↔ ∃ x ∈ g, rd_entry0_sat_l(x,y,π))⟫

variable (ZC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l ZC
local notation "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 沿新原图一次收集原泛型像。新根到每行的箭头给出确切的临界元素与理想，
    每个后继仍由原滤子产生，换码得到的箭头与已选定的新边完全一致。 -/
theorem il_recode_successors_l {ω α T Q G z E N K κ J H c X R c' X' V r ι κ' J' : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) (arrows : Il_recode_arrows_d I T E G K)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (dst : Smdl_d I c' X' V)
    (zr : Rd_entry_d z r E) (pack : KPair_d M r c' ι)
    (κX : M.mem κ X) (JX : M.mem J X) (κι : Rd_entry_d κ κ' ι) (Jι : Rd_entry_d J J' ι)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) :
    ∃ H', Rd_entry_d z c' N ∧ Il_input_successors_d Z ω α N K z κ' J' H' ∧
      ∀ i u, Rd_entry_d i u H' → M.mem i α ∧ ∃ k p d π h, M.SuccessorOf i k ∧ Rd_entry_d k p E ∧
        KPair_d M p d π ∧ Rd_entry_d i h H ∧ ∀ y, M.mem y u ↔ ∃ x, M.mem x h ∧ Rd_entry_d x y π := by
  have new := il_recode_diagram_l Z hw diag rows arrows
  have start := (rows.read_model z c').mpr ⟨r,ι,zr,pack⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => z⟩
  let φ : UnarySchema 0 := {code := closedₛ .existsE (KP.succ0_m (.bound 1) .newest)}
  obtain ⟨D,dom⟩ := ZF.separation_exists_d Z φ ρ α
  have sdom i : M.mem i D ↔ M.mem i α ∧ ∃ k, M.SuccessorOf i k :=
    (dom i).trans (and_congr_right fun _ => by
      simp only [schema_read, φ, Formula.satisfies_exists_iff, KP.succ0_sat_l Z.1]
      rfl)
  let η : Env M 2 := ⟨Fin.cases E (fun _ => H),fun _ => z⟩
  let ψ : BinarySchema 2 := {code := closedₛ il_recode_filter_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have spec i l : ψ.denote η i l ↔ Il_recode_filter_d E H i l := readₛ il_recode_filter_sat_l Z.1 ..
  have total i (iD : M.mem i D) : ∃ l, ψ.denote η i l := by
    obtain ⟨iα,k,s⟩ := (sdom i).mp iD
    have kα := diag.order.ordinal.transitive i iα k s.predecessor_mem
    obtain ⟨m,Y,S,p,d,Y',S',π,row⟩ := rows.node_l Z diag kα
    obtain ⟨h,ih,read⟩ := steps.2 i k iα s
    let ζ : Env M 2 := ⟨Fin.cases h (fun _ => π),fun _ => z⟩
    let χ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))}
    have r₀ y : χ.denote ζ y ↔ ∃ x, M.mem x h ∧ Rd_entry_d x y π := by
      simp only [χ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain ⟨l,sep⟩ := ZF.separation_exists_d Z χ ζ Y'
    have rs y : M.mem y l ↔ ∃ x, M.mem x h ∧ Rd_entry_d x y π :=
      (sep y).trans ((and_congr_right fun _ => r₀ y).trans
        ⟨And.right,fun ⟨x,xh,xy⟩ => ⟨row.bij.1.1.output_mem_of_pairMember xy,x,xh,xy⟩⟩)
    exact ⟨l,(spec i l).mpr ⟨k,p,d,π,h,s,row.archive,row.code,ih,rs⟩⟩
  obtain ⟨A,collect⟩ := ZF.collection_exists_d Z ψ η D total
  obtain ⟨H',fn,selected⟩ := ZFC.uniformize_formula_l I ZC ψ η (X := D) (Y := A) collect
  refine ⟨H',start,⟨fn.1,?_⟩,fun i l il =>
    ⟨((sdom i).mp (fn.input_mem_of_pairMember il)).1,(spec i l).mp (selected i l il)⟩⟩
  intro i k iα s
  have kα := diag.order.ordinal.transitive i iα k s.predecessor_mem
  obtain ⟨l,_,il⟩ := fn.2.2 i ((sdom i).mpr ⟨iα,k,s⟩)
  obtain ⟨k',p',a',π',h',s',kp',pcode,ih',lread⟩ := (spec i l).mp (selected i l il)
  have ke := Structure.SuccessorOf.predecessor_eq Z.1 (diag.order.ordinal.mem kα) s s'
  subst k'
  obtain ⟨m,Y,S,p,d,Y',S',π,row⟩ := rows.node_l Z diag kα
  obtain ⟨n,U',V',q,b,U'',V'',σ,col⟩ := rows.node_l Z diag iα
  have ep := rows.archives.2 k p' p kp' row.archive
  subst p'
  have ep := (kpair_injective_l M pcode row.code).2
  subst π'
  obtain ⟨g,ig,step⟩ := steps.2 i k iα s
  have eg := steps.1.2 i h' g ih' ig
  subst h'
  refine ⟨l,il,fun p₁ τ K₀ d₁ Y₁ S₁ b₁ U₁ V₁ j₁ zp₁ kk₁ jj₁ kd₁ src' ib₁ dst' kj₁ => ?_⟩
  have e₂ := rows.models.2 k d₁ d kd₁ row.new_entry
  have e₃ := rows.models.2 i b₁ b ib₁ col.new_entry
  subst d₁ b₁
  obtain ⟨ex,er⟩ := smdl_unique_l I src' row.new_model
  obtain ⟨ey,es⟩ := smdl_unique_l I dst' col.new_model
  subst Y₁ S₁ U₁ V₁
  obtain ⟨_,_,p₀,zp₀⟩ := arrows.edges_l Z diag zp₁
  obtain ⟨_,_,j₀,kj₀⟩ := arrows.edges_l Z diag kj₁
  have mp := diag.elementary z k p₀ c X R m Y S zp₀ root row.old_entry src row.old_model
  have np := new.elementary z k p₁ c' X' V d Y' S' zp₁ start row.new_entry dst row.new_model
  obtain ⟨κ₀,kY,κp⟩ := mp.1.1.2.2 κ κX
  obtain ⟨J₀,jY,Jp⟩ := mp.1.1.2.2 J JX
  have cp := arrows.read z k p₀ r p c' d ι π p₁ zp₀ zr row.archive pack row.code zp₁
  have image {a a' x y : M.Domain} (aa' : Rd_entry_d a a' ι) (ax : Rd_entry_d a x p₀) (ay : Rd_entry_d a' y p₁)
      (xY : M.mem x Y) : Rd_entry_d x y π := by
    obtain ⟨z,_,xz⟩ := row.bij.1.1.2.2 x xY
    have az := (cp.2 a' z).mpr ⟨a,x,aa',ax,xz⟩
    exact np.1.1.1.2 a' z y az ay ▸ xz
  have localKP := mp.native_models_l Z hw src row.old_model kx
  have ext : Rf_ext_d I X R := fun a ha b hb eq => congrArg Subtype.val
    (kx.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun t => eq t.val t.property))
  have th₀ := th.map_l I Z hw src row.old_model mp
  have un₀ := il_uniform_image_l Z hw src row.old_model ext (mp.extensional_l Z hw src row.old_model ext) mp κp un
  have orig := step p₀ κ₀ J₀ m Y S n U' V' j₀ zp₀ κp Jp row.old_entry row.old_model col.old_entry col.old_model kj₀
  obtain ⟨h,j,cert,hr,jr⟩ := il_succ_recode_l Z hw row.old_model row.new_model row.elem row.bij
    (image κι κp kk₁ kY) (image Jι Jp jj₁ jY) localKP th₀ un₀ col.new_model col.elem col.bij orig
  have eh := Z.1.eq_of_same_members h l (fun x => (hr x).trans (lread x).symm)
  have copy : Il_arrow_copy_d π j₀ σ j := ⟨(cert.arrow_l Z).2.1.1.1.1,jr⟩
  have ej := copy.unique_l Z (arrows.read k i j₀ p q d b π σ j₁ kj₀ row.archive col.archive row.code col.code kj₁)
  exact eh ▸ ej ▸ cert

end YesMetaZFC.SetTheory.Pmax
