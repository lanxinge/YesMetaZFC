import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericArrows
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion

section _merged_0_RelationHistoryNumericDiagram
/-! # 换码原图的初等性、合成及极限满覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Il_recode_node_d (J : kpair_convention_l.Interpretation M)
    (ω Q E N i c X R p d Y S π : M.Domain) : Prop where
  old_entry : Rd_entry_d i c Q
  old_model : Smdl_d J c X R
  archive : Rd_entry_d i p E
  code : KPair_d M p d π
  new_entry : Rd_entry_d i d N
  new_model : Smdl_d J d Y S
  bij : M.IsSetBijectionFromTo J π X Y
  elem : Smap_d J ω c d X Y π

theorem Il_recode_rows_d.node_l {ω α T Q G E N i : M.Domain}
    (rows : Il_recode_rows_d I ω α Q E N) (diag : It_diagram_d I ω α T Q G) (iα : M.mem i α) :
    ∃ c X R p d Y S π, Il_recode_node_d I ω Q E N i c X R p d Y S π := by
  obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
  obtain_dep ⟨p,ip⟩ := (rows.archive_domain i).mp iα
  obtain_dep ⟨d,Y,S,π,code,dst,bij,elem⟩ := rows.read i p c X R ip ic src
  exact_pack ⟨c,X,R,p,d,Y,S,π,ic,src,ip,code,(rows.read_model i d).mpr ⟨p,π,ip,code⟩,dst,bij,elem⟩

theorem Il_recode_arrows_d.edges_l {ω α T Q G E K i j l : M.Domain}
    (arrows : Il_recode_arrows_d I T E G K) (diag : It_diagram_d I ω α T Q G)
    (edge : It_map_d K i j l) : M.mem i α ∧ M.mem j α ∧ ∃ f, It_map_d G i j f := by
  obtain_dep ⟨r,pair,rl⟩ := edge
  have rT := (arrows.domain r).mpr ⟨l,rl⟩
  exact ⟨(diag.order.bound i j ⟨r,pair,rT⟩).1,(diag.order.bound i j ⟨r,pair,rT⟩).2,
    ((diag.map_domain r).mp rT).imp fun _ h => ⟨r,pair,h⟩⟩

theorem Il_recode_arrows_d.image_edge_l {T E G K i j f : M.Domain}
    (arrows : Il_recode_arrows_d I T E G K)
    (dom : M.IsDomainOf I T G) (edge : It_map_d G i j f) : ∃ l, It_map_d K i j l := by
  obtain_dep ⟨r,pair,rf⟩ := edge
  exact ((arrows.domain r).mp ((dom r).mpr ⟨f,rf⟩)).imp fun _ h => ⟨r,pair,h⟩

include Z in
theorem Il_arrow_copy_d.unique_l {π f σ u v : M.Domain}
    (h : Il_arrow_copy_d π f σ u) (k : Il_arrow_copy_d π f σ v) : u = v :=
  (show M.IsSetRelation I u from h.1).eq_of_pairMember_iff Z.1 k.1 (fun x y => (h.2 x y).trans (k.2 x y).symm)

/-- 实际数值过渡图继承原图的全部初等性、恒等与合成律。 -/
theorem il_recode_diagram_l {ω α T Q G E N K : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) (arrows : Il_recode_arrows_d I T E G K) :
    It_diagram_d I ω α T N K := by
  refine_pack ⟨diag.order,rows.models,rows.model_domain,?_,arrows.function,arrows.domain,?_,?_,?_⟩
  · intro i d id
    obtain_dep ⟨c,X,R,p,d',Y,S,π,row⟩ := rows.node_l Z diag ((rows.model_domain i).mpr ⟨d,id⟩)
    exact ⟨Y,S,rows.models.2 i d' d row.new_entry id ▸ row.new_model⟩
  · intro i j l d P S b U W ij id jb src' dst'
    obtain_dep ⟨iα,jα,f,old⟩ := arrows.edges_l Z diag ij
    obtain_dep ⟨c,X,R,p,d',P',S',π,row⟩ := rows.node_l Z diag iα
    obtain_dep ⟨a,Y,V,q,b',U',W',σ,col⟩ := rows.node_l Z diag jα
    have ed := rows.models.2 i d' d row.new_entry id
    have eb := rows.models.2 j b' b col.new_entry jb
    subst d' b'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I row.new_model src'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I col.new_model dst'
    have map := diag.elementary i j f c X R a Y V old row.old_entry col.old_entry row.old_model col.old_model
    obtain_dep ⟨w,we,test⟩ := il_arrow_copy_l Z hw row.old_model src' row.bij row.elem map col.elem
    exact (test.unique_l Z (arrows.read i j f p q d b π σ l old row.archive col.archive row.code col.code ij)) ▸ we
  · intro i l ii x y xy
    obtain_dep ⟨iα,_,f,old⟩ := arrows.edges_l Z diag ii
    obtain_dep ⟨c,X,R,p,d,Y,S,π,row⟩ := rows.node_l Z diag iα
    obtain_dep ⟨a,b,ax,ab,by₀⟩ := (arrows.read i i f p p d d π π l old row.archive row.archive row.code row.code ii).2 x y |>.mp xy
    exact row.bij.1.1.1.2 a x y ax ((diag.identity i f old a b ab).symm ▸ by₀)
  · intro i j k f g h ij jk ik x y z xy yz
    obtain_dep ⟨iα,jα,f₀,f₁⟩ := arrows.edges_l Z diag ij
    obtain_dep ⟨_,kα,g₀,g₁⟩ := arrows.edges_l Z diag jk
    obtain_dep ⟨_,_,h₀,h₁⟩ := arrows.edges_l Z diag ik
    obtain_dep ⟨c,X,R,p,d,P,S,π,row⟩ := rows.node_l Z diag iα
    obtain_dep ⟨a,Y,V,q,b,U,W,σ,col⟩ := rows.node_l Z diag jα
    obtain_dep ⟨e,L,B,r,e',L',B',τ,last⟩ := rows.node_l Z diag kα
    have f₂ := arrows.read i j f₀ p q d b π σ f f₁ row.archive col.archive row.code col.code ij
    have g₂ := arrows.read j k g₀ q r b e' σ τ g g₁ col.archive last.archive col.code last.code jk
    have h₂ := arrows.read i k h₀ p r d e' π τ h h₁ row.archive last.archive row.code last.code ik
    obtain_dep ⟨a₀,b₀,ax,ab,by₀⟩ := (f₂.2 x y).mp xy
    obtain_dep ⟨b₁,c₀,by₁,bc,cz⟩ := (g₂.2 y z).mp yz
    have eq := col.bij.1.2 b₁ b₀ y by₁ by₀
    exact (h₂.2 x z).mpr ⟨a₀,c₀,ax,diag.comp i j k f₀ g₀ h₀ f₁ g₁ h₁ a₀ b₀ c₀ ab (eq ▸ bc),cz⟩

/-- 同一极限的原腿覆盖在各端双射下仍覆盖全部新值。 -/
theorem il_recode_limits_l {ω α T Q G E N K : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) (arrows : Il_recode_arrows_d I T E G K)
    (limits : Il_input_limits_d Z α Q G) : Il_input_limits_d Z α N K := by
  intro i d P S iα lim id dst y yP
  obtain_dep ⟨c,X,R,p,d',P',S',π,row⟩ := rows.node_l Z diag iα
  have ed := rows.models.2 i d' d row.new_entry id
  subst d'
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I row.new_model dst
  obtain_dep ⟨v,vX,vy⟩ := row.bij.2 y yP
  obtain_dep ⟨k,ki,f,x,kf,xv⟩ := limits i c X R iα lim row.old_entry row.old_model v vX
  obtain_dep ⟨a,Y,W,q,b,U,T',σ,col⟩ := rows.node_l Z diag (diag.order.ordinal.transitive i iα k ki)
  obtain_dep ⟨l,kl⟩ := arrows.image_edge_l Z diag.map_domain kf
  have map := diag.elementary k i f a Y W c X R kf col.old_entry row.old_entry col.old_model row.old_model
  obtain_dep ⟨x',_,xx⟩ := col.bij.1.1.2.2 x (map.1.1.input_mem_of_pairMember xv)
  have test := arrows.read k i f q p b d σ π l kf col.archive row.archive col.code row.code kl
  exact_pack ⟨k,ki,l,x',kl,(test.2 x' y).mpr ⟨x,v,xx,xv,vy⟩⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryNumericDiagram

section _merged_1_RelationHistoryNumericSuccessors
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
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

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
  obtain_dep ⟨D,dom⟩ := ZF.separation_exists_d Z φ ρ α
  have sdom i : M.mem i D ↔ M.mem i α ∧ ∃ k, M.SuccessorOf i k :=
    (dom i).trans (and_congr_right fun _ => by
      simp only [schema_read, φ, Formula.satisfies_exists_iff, KP.succ0_sat_l Z.1]
      rfl)
  let η : Env M 2 := ⟨Fin.cases E (fun _ => H),fun _ => z⟩
  let ψ : BinarySchema 2 := {code := closedₛ il_recode_filter_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have spec i l : ψ.denote η i l ↔ Il_recode_filter_d E H i l := readₛ il_recode_filter_sat_l Z.1 ..
  have total i (iD : M.mem i D) : ∃ l, ψ.denote η i l := by
    obtain_dep ⟨iα,k,s⟩ := (sdom i).mp iD
    have kα := diag.order.ordinal.transitive i iα k s.predecessor_mem
    obtain_dep ⟨m,Y,S,p,d,Y',S',π,row⟩ := rows.node_l Z diag kα
    obtain_dep ⟨h,ih,read⟩ := steps.2 i k iα s
    let ζ : Env M 2 := ⟨Fin.cases h (fun _ => π),fun _ => z⟩
    let χ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))}
    have r₀ y : χ.denote ζ y ↔ ∃ x, M.mem x h ∧ Rd_entry_d x y π := by
      simp only [χ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
      rfl
    obtain_dep ⟨l,sep⟩ := ZF.separation_exists_d Z χ ζ Y'
    have rs y : M.mem y l ↔ ∃ x, M.mem x h ∧ Rd_entry_d x y π :=
      (sep y).trans ((and_congr_right fun _ => r₀ y).trans
        ⟨And.right,fun ⟨x,xh,xy⟩ => ⟨row.bij.1.1.output_mem_of_pairMember xy,x,xh,xy⟩⟩)
    exact ⟨l,(spec i l).mpr ⟨k,p,d,π,h,s,row.archive,row.code,ih,rs⟩⟩
  obtain_dep ⟨A,collect⟩ := ZF.collection_exists_d Z ψ η D total
  obtain_dep ⟨H',fn,selected⟩ := ZFC.uniformize_formula_l I ZC ψ η (X := D) (Y := A) collect
  refine ⟨H',start,⟨fn.1,?_⟩,fun i l il =>
    ⟨((sdom i).mp (fn.input_mem_of_pairMember il)).1,(spec i l).mp (selected i l il)⟩⟩
  intro i k iα s
  have kα := diag.order.ordinal.transitive i iα k s.predecessor_mem
  obtain_dep ⟨l,_,il⟩ := fn.2.2 i ((sdom i).mpr ⟨iα,k,s⟩)
  obtain_dep ⟨k',p',a',π',h',s',kp',pcode,ih',lread⟩ := (spec i l).mp (selected i l il)
  have ke := Structure.SuccessorOf.predecessor_eq Z.1 (diag.order.ordinal.mem kα) s s'
  subst k'
  obtain_dep ⟨m,Y,S,p,d,Y',S',π,row⟩ := rows.node_l Z diag kα
  obtain_dep ⟨n,U',V',q,b,U'',V'',σ,col⟩ := rows.node_l Z diag iα
  have ep := rows.archives.2 k p' p kp' row.archive
  subst p'
  have ep := (kpair_injective_l M pcode row.code).2
  subst π'
  obtain_dep ⟨g,ig,step⟩ := steps.2 i k iα s
  have eg := steps.1.2 i h' g ih' ig
  subst h'
  refine ⟨l,il,fun p₁ τ K₀ d₁ Y₁ S₁ b₁ U₁ V₁ j₁ zp₁ kk₁ jj₁ kd₁ src' ib₁ dst' kj₁ => ?_⟩
  have e₂ := rows.models.2 k d₁ d kd₁ row.new_entry
  have e₃ := rows.models.2 i b₁ b ib₁ col.new_entry
  subst d₁ b₁
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I src' row.new_model
  obtain_dep ⟨ey,es⟩ := smdl_unique_l I dst' col.new_model
  subst Y₁ S₁ U₁ V₁
  obtain_dep ⟨_,_,p₀,zp₀⟩ := arrows.edges_l Z diag zp₁
  obtain_dep ⟨_,_,j₀,kj₀⟩ := arrows.edges_l Z diag kj₁
  have mp := diag.elementary z k p₀ c X R m Y S zp₀ root row.old_entry src row.old_model
  have np := new.elementary z k p₁ c' X' V d Y' S' zp₁ start row.new_entry dst row.new_model
  obtain_dep ⟨κ₀,kY,κp⟩ := mp.1.1.2.2 κ κX
  obtain_dep ⟨J₀,jY,Jp⟩ := mp.1.1.2.2 J JX
  have cp := arrows.read z k p₀ r p c' d ι π p₁ zp₀ zr row.archive pack row.code zp₁
  have image {a a' x y : M.Domain} (aa' : Rd_entry_d a a' ι) (ax : Rd_entry_d a x p₀) (ay : Rd_entry_d a' y p₁)
      (xY : M.mem x Y) : Rd_entry_d x y π := by
    obtain_dep ⟨z,_,xz⟩ := row.bij.1.1.2.2 x xY
    have az := (cp.2 a' z).mpr ⟨a,x,aa',ax,xz⟩
    exact np.1.1.1.2 a' z y az ay ▸ xz
  have localKP := mp.native_models_l Z hw src row.old_model kx
  have ext : Rf_ext_d I X R := fun a ha b hb eq => congrArg Subtype.val
    (kx.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun t => eq t.val t.property))
  have th₀ := th.map_l I Z hw src row.old_model mp
  have un₀ := il_uniform_image_l Z hw src row.old_model ext (mp.extensional_l Z hw src row.old_model ext) mp κp un
  have orig := step p₀ κ₀ J₀ m Y S n U' V' j₀ zp₀ κp Jp row.old_entry row.old_model col.old_entry col.old_model kj₀
  obtain_dep ⟨h,j,cert,hr,jr⟩ := il_succ_recode_l Z hw row.old_model row.new_model row.elem row.bij
    (image κι κp kk₁ kY) (image Jι Jp jj₁ jY) localKP th₀ un₀ col.new_model col.elem col.bij orig
  have eh := Z.1.eq_of_same_members h l (fun x => (hr x).trans (lread x).symm)
  have copy : Il_arrow_copy_d π j₀ σ j := ⟨(cert.arrow_l Z).2.1.1.1.1,jr⟩
  have ej := copy.unique_l Z (arrows.read k i j₀ p q d b π σ j₁ kj₀ row.archive col.archive row.code col.code kj₁)
  exact eh ▸ ej ▸ cert

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryNumericSuccessors
