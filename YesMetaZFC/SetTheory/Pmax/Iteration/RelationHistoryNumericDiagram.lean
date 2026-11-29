import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericArrows

/-! # 换码原图的初等性、合成及极限满覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
  obtain ⟨p,ip⟩ := (rows.archive_domain i).mp iα
  obtain ⟨d,Y,S,π,code,dst,bij,elem⟩ := rows.read i p c X R ip ic src
  exact ⟨c,X,R,p,d,Y,S,π,ic,src,ip,code,(rows.read_model i d).mpr ⟨p,π,ip,code⟩,dst,bij,elem⟩

theorem Il_recode_arrows_d.edges_l {ω α T Q G E K i j l : M.Domain}
    (arrows : Il_recode_arrows_d I T E G K) (diag : It_diagram_d I ω α T Q G)
    (edge : It_map_d K i j l) : M.mem i α ∧ M.mem j α ∧ ∃ f, It_map_d G i j f := by
  obtain ⟨r,pair,rl⟩ := edge
  have rT := (arrows.domain r).mpr ⟨l,rl⟩
  exact ⟨(diag.order.bound i j ⟨r,pair,rT⟩).1,(diag.order.bound i j ⟨r,pair,rT⟩).2,
    ((diag.map_domain r).mp rT).imp fun _ h => ⟨r,pair,h⟩⟩

theorem Il_recode_arrows_d.image_edge_l {T E G K i j f : M.Domain}
    (arrows : Il_recode_arrows_d I T E G K)
    (dom : M.IsDomainOf I T G) (edge : It_map_d G i j f) : ∃ l, It_map_d K i j l := by
  obtain ⟨r,pair,rf⟩ := edge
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
  refine ⟨diag.order,rows.models,rows.model_domain,?_,arrows.function,arrows.domain,?_,?_,?_⟩
  · intro i d id
    obtain ⟨c,X,R,p,d',Y,S,π,row⟩ := rows.node_l Z diag ((rows.model_domain i).mpr ⟨d,id⟩)
    exact ⟨Y,S,rows.models.2 i d' d row.new_entry id ▸ row.new_model⟩
  · intro i j l d P S b U W ij id jb src' dst'
    obtain ⟨iα,jα,f,old⟩ := arrows.edges_l Z diag ij
    obtain ⟨c,X,R,p,d',P',S',π,row⟩ := rows.node_l Z diag iα
    obtain ⟨a,Y,V,q,b',U',W',σ,col⟩ := rows.node_l Z diag jα
    have ed := rows.models.2 i d' d row.new_entry id
    have eb := rows.models.2 j b' b col.new_entry jb
    subst d' b'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I row.new_model src'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I col.new_model dst'
    have map := diag.elementary i j f c X R a Y V old row.old_entry col.old_entry row.old_model col.old_model
    obtain ⟨w,we,test⟩ := il_arrow_copy_l Z hw row.old_model src' row.bij row.elem map col.elem
    exact (test.unique_l Z (arrows.read i j f p q d b π σ l old row.archive col.archive row.code col.code ij)) ▸ we
  · intro i l ii x y xy
    obtain ⟨iα,_,f,old⟩ := arrows.edges_l Z diag ii
    obtain ⟨c,X,R,p,d,Y,S,π,row⟩ := rows.node_l Z diag iα
    obtain ⟨a,b,ax,ab,by₀⟩ := (arrows.read i i f p p d d π π l old row.archive row.archive row.code row.code ii).2 x y |>.mp xy
    exact row.bij.1.1.1.2 a x y ax ((diag.identity i f old a b ab).symm ▸ by₀)
  · intro i j k f g h ij jk ik x y z xy yz
    obtain ⟨iα,jα,f₀,f₁⟩ := arrows.edges_l Z diag ij
    obtain ⟨_,kα,g₀,g₁⟩ := arrows.edges_l Z diag jk
    obtain ⟨_,_,h₀,h₁⟩ := arrows.edges_l Z diag ik
    obtain ⟨c,X,R,p,d,P,S,π,row⟩ := rows.node_l Z diag iα
    obtain ⟨a,Y,V,q,b,U,W,σ,col⟩ := rows.node_l Z diag jα
    obtain ⟨e,L,B,r,e',L',B',τ,last⟩ := rows.node_l Z diag kα
    have f₂ := arrows.read i j f₀ p q d b π σ f f₁ row.archive col.archive row.code col.code ij
    have g₂ := arrows.read j k g₀ q r b e' σ τ g g₁ col.archive last.archive col.code last.code jk
    have h₂ := arrows.read i k h₀ p r d e' π τ h h₁ row.archive last.archive row.code last.code ik
    obtain ⟨a₀,b₀,ax,ab,by₀⟩ := (f₂.2 x y).mp xy
    obtain ⟨b₁,c₀,by₁,bc,cz⟩ := (g₂.2 y z).mp yz
    have eq := col.bij.1.2 b₁ b₀ y by₁ by₀
    exact (h₂.2 x z).mpr ⟨a₀,c₀,ax,diag.comp i j k f₀ g₀ h₀ f₁ g₁ h₁ a₀ b₀ c₀ ab (eq ▸ bc),cz⟩

/-- 同一极限的原腿覆盖在各端双射下仍覆盖全部新值。 -/
theorem il_recode_limits_l {ω α T Q G E N K : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) (arrows : Il_recode_arrows_d I T E G K)
    (limits : Il_input_limits_d Z α Q G) : Il_input_limits_d Z α N K := by
  intro i d P S iα lim id dst y yP
  obtain ⟨c,X,R,p,d',P',S',π,row⟩ := rows.node_l Z diag iα
  have ed := rows.models.2 i d' d row.new_entry id
  subst d'
  obtain ⟨rfl,rfl⟩ := smdl_unique_l I row.new_model dst
  obtain ⟨v,vX,vy⟩ := row.bij.2 y yP
  obtain ⟨k,ki,f,x,kf,xv⟩ := limits i c X R iα lim row.old_entry row.old_model v vX
  obtain ⟨a,Y,W,q,b,U,T',σ,col⟩ := rows.node_l Z diag (diag.order.ordinal.transitive i iα k ki)
  obtain ⟨l,kl⟩ := arrows.image_edge_l Z diag.map_domain kf
  have map := diag.elementary k i f a Y W c X R kf col.old_entry row.old_entry col.old_model row.old_model
  obtain ⟨x',_,xx⟩ := col.bij.1.1.2.2 x (map.1.1.input_mem_of_pairMember xv)
  have test := arrows.read k i f q p b d σ π l kf col.archive row.archive col.code row.code kl
  exact ⟨k,ki,l,x',kl,(test.2 x' y).mpr ⟨x,v,xx,xv,vy⟩⟩

end YesMetaZFC.SetTheory.Pmax
