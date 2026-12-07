import YesMetaZFC.SetTheory.Pmax.Iteration.RelationBadTailPair
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory

/-! # 良基双行在同一实际坍塌中的模型及迭代图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 小行的箭头是原史图与该实际行的坍塌同构的复合。 -/
noncomputable def Il_collapsed_leg_d (I₀ : kpair_convention_l.Interpretation M)
    (ω z i Q G d' D' k : M.Domain) : Prop :=
  ∃ a B L p h, Rd_entry_d i a Q ∧ Smdl_d I₀ a B L ∧ It_map_d G z i p ∧
    M.IsSetBijectionFromTo I₀ h B D' ∧ Smap_d I₀ ω a d' B D' h ∧
    ∀ x y, Rd_entry_d x y k ↔ ∃ u, Rd_entry_d x u p ∧ Rd_entry_d u y h

/-- 先坍塌实际大行，再由标记的全部成员取得小模型。两条根箭头由各自的原历史组成，
    同一个根比较图保证它们在小根上的值一致。 -/
theorem il_lifted_stage_l {ω α T Q G Q' G' A F z κ J V c N R d D S i b Y E : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (zd : Rd_entry_d z d Q) (srcD : Smem_d I d D S) (trD : M.TransitiveSet D)
    (srcN : Smem_d I c N R) (trN : M.TransitiveSet N)
    (lift : Il_lifted_d Z ω z κ J V c D D (fun j : Fin 8 => [α,T,Q,G,Q',G',A,F].get j))
    (ib : Rd_entry_d i b Q') (row : Smdl_d I b Y E)
    (wf : WellFounded (smdl_structure_l I (R := E) row.2.1).mem) :
    ∃ N' D' c' R' d' S' j k, M.TransitiveSet N' ∧ M.TransitiveSet D' ∧ M.mem D' N' ∧
      Smem_d I c' N' R' ∧ Smem_d I d' D' S' ∧ Smap_d I ω c c' N N' j ∧ Smap_d I ω d d' D D' k ∧
      Rd_entry_d D D' j ∧ Il_collapsed_leg_d I ω z i Q G d' D' k ∧
      ∀ x, M.mem x D → ∀ y, Rd_entry_d x y k ↔ Rd_entry_d x y j := by
  have big : It_diagram_d I ω α T Q' G' := lift.1
  have pair : Il_pair_rows_d I α Q G Q' G' A F := lift.2.1
  have zc : Rd_entry_d z c Q' := lift.2.2.1.1
  have zD : Rd_entry_d z D A := lift.2.2.1.2.1
  obtain_dep ⟨f₀,zf,identity⟩ := lift.2.2.1.2.2
  have hi := (big.model_domain i).mpr ⟨b,ib⟩
  obtain_dep ⟨a,B,L,ia,lo⟩ := small.model_l Z hi
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z small linear hz ((small.model_domain z).mpr ⟨d,zd⟩) hi
  obtain_dep ⟨q,zq⟩ := il_root_map_l Z big linear hz ((big.model_domain z).mpr ⟨c,zc⟩) hi
  obtain_dep ⟨m,im⟩ := (pair.marker_domain i).mp hi
  obtain ⟨f,if₀⟩ := (pair.factor_domain i).mp hi
  have bp := big.elementary z i q c N R b Y E zq zc ib srcN.1 row
  have sp := small.elementary z i p d D S a B L zp zd ia srcD.1 lo
  have sourceExt : Rf_ext_d I N R := fun x hx y hy same => congrArg Subtype.val
    ((smem_ext_l I srcN.1 srcN.2 trN Z.1).eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun t => same t.val t.property))
  have ext : Wc_ext_d Y E := bp.extensional_l Z hw srcN.1 row sourceExt
  have well : Wf_rel_d Y E := by
    intro A sub ne
    apply Classical.byContradiction
    intro bad
    have none (x : (smdl_structure_l I (R := E) row.2.1).Domain) : ¬ M.mem x.val A := by
      induction x using wf.induction with
      | h x ih =>
        intro ax
        exact bad ⟨x.val,ax,fun y ay yx => ih ⟨y,sub y ay⟩ yx ay⟩
    exact ne.elim fun x hx => none ⟨x,sub x hx⟩ hx
  obtain_dep ⟨N',g,_,c',R',trN',_,onto,large,iso,_,_,_⟩ := wc_smaps_l Z hw row well ext
  obtain_dep ⟨j,jm,jread⟩ := smap_comp_l I Z bp iso
  obtain_dep ⟨_,fn,ran,_⟩ := pair.row i m f a B L b Y E im if₀ ia ib lo row
  have dm := pair.marker_move z i q D m zq zD im
  obtain_dep ⟨D',dN',md⟩ := onto.1.1.2.2 m (bp.1.1.output_mem_of_pairMember dm)
  have dN := bp.1.1.input_mem_of_pairMember dm
  have dj := (jread D D').mpr ⟨dN,m,dm,md⟩
  have trD' : M.TransitiveSet D' := by
    let φ : Formula 1 1 := Formula.isTransitive .newest
    let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
    let σ : Env M 1 := ⟨fun _ => D',fun _ => D'⟩
    have dφ : φ.IsDelta0 := .forallMem _ (.forallMem _ (.mem ..))
    have move := smap_delta_l I Z hw trN trN' srcN large jm φ (by decide) dφ ρ σ (fun _ => dj)
    exact (Formula.satisfies_isTransitive_iff σ .newest).mp (move.mp ((Formula.satisfies_isTransitive_iff ρ .newest).mpr trD))
  have nonempty : ∃ x, M.mem x D' := by
    obtain_dep ⟨x,hx⟩ := lo.2.1
    obtain_dep ⟨y,hy,xy⟩ := fn.1.2.2 x hx
    obtain_dep ⟨v,_,yv⟩ := onto.1.1.2.2 y hy
    exact ⟨v,((large.2 v D').mp ((iso.relation_l I Z hw row large.1 yv md).mp ((ran y).mpr ⟨x,xy⟩))).2.2⟩
  obtain_dep ⟨d',S',sm,rel⟩ := smdl_membership_l I Z nonempty
  have small' : Smem_d I d' D' S' := ⟨sm,rel⟩
  obtain_dep ⟨h,hbijection,hm,hread⟩ := pair.collapsed_cut_l Z hw im if₀ ia ib lo row large trN' iso onto md small'
  obtain_dep ⟨k,km,kread⟩ := smap_comp_l I Z sp hm
  have le x (hx : M.mem x D) y (xy : Rd_entry_d x y k) : Rd_entry_d x y j := by
    obtain_dep ⟨_,u,xu,uy⟩ := (kread x y).mp xy
    obtain_dep ⟨v,uv,vy⟩ := (hread u y).mp uy
    obtain_dep ⟨v',_,xv'⟩ := bp.1.1.2.2 x (trN D dN x hx)
    have x0 := (identity x x).mpr ⟨hx,rfl⟩
    have uv' := pair.commute z i p q f₀ f zp zq zf if₀ x u x v' xu x0 xv'
    have eq := fn.1.1.2 u v' v uv' uv
    exact (jread x y).mpr ⟨trN D dN x hx,v,eq ▸ xv',vy⟩
  refine_pack ⟨N',D',c',R',d',S',j,k,trN',trD',dN',large,small',jm,km,dj,?_,?_⟩
  · exact_pack ⟨a,B,L,p,h,ia,lo,zp,hbijection,hm,fun x y => (kread x y).trans
      ⟨And.right,fun ⟨u,xu,uy⟩ => ⟨sp.1.1.input_mem_of_pairMember xu,u,xu,uy⟩⟩⟩
  · intro x hx y
    refine ⟨le x hx y,fun xy => ?_⟩
    obtain_dep ⟨y',_,xy'⟩ := km.1.1.2.2 x hx
    exact jm.1.1.1.2 x y' y (le x hx y' xy') xy ▸ xy'

end YesMetaZFC.SetTheory.Pmax
