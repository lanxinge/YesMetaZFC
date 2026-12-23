import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelWellFounded

/-! # 有界代表上的良基性不需要幂集公理
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f g P P' i x y a b A V n t h H : M.Domain}
variable {D F q p u v w E E' B J L Q s T U W H' R' C₀ K K' O : M.Domain}
variable {C Z₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (source : Ep_source_d I ω d K X R) (owner : Ep_source_d I ω d K' Y S)
    (dc : Dc_d I ω) (branches : Sc_branch_d ω X) (other : Sc_branch_d ω Y)
    (fx : M.mem F X) (agree : Ea_agree_d ω d Y X) (loc : It_local_d I ω Y S d L F)
include Z source owner dc branches other fx agree loc

/-- 任取一个属于施加源的传递集合 B。由 B 中的代表及定义域给出的
全部直极限元素构成良基子关系。只在 B 中筛选，不需要收集任意值域的函数空间。 -/
theoremₛ It_local_d.bounded_wf_l (sys : Ep_system_d I ω d L X R F J O H A p T V)
    (lim : Di_limit_d A p T V q C W) (bx : M.mem B X) (tr : M.TransitiveSet B)
    (bound : ∀ E, M.mem E C₀ → ∃ a f D, M.mem f B ∧ M.mem D B ∧ Fn0_d D X f ∧
      Ep_repr_d q a f E) : Wf_rel_d C₀ W := by
  have hw := source.omega
  haveₛ⟨c,model⟩ := source.code
  have own := loc.measures_l Z hw (owner.read_source_l Z) owner.code owner.theory
  have family := own.transfer_l agree
  have lx := own.length_l Z source fx
  have jx := ep_indices_mem_l Z source lx sys.indices
  have sub := source.transitive _ bx
  haveₛ⟨D,dx,nodes⟩ := eb_nodes_l Z source lx bx jx bx bx
  let φ : BinarySchema 0 := {code := .mem 1 0}
  haveₛ⟨R',rx,_,rel⟩ := sc_relation_source_l Z hw source.transitive model source.theory φ
    (.mem ..) ⟨Fin.elim0,fun _ => B⟩ (fun i => Fin.elim0 i) bx bx
  have read x y : Rd_entry_d x y R' ↔ M.mem x B ∧ M.mem y B ∧ M.mem x y :=
    (rel x y).trans (and_congr_right fun _ => and_congr_right fun _ => Iff.rfl)
  have cmp x y (xb : M.mem x B) (yb : M.mem y B) : Rd_entry_d x y R' ↔ Rd_entry_d x y R := by
    rw [read,show Rd_entry_d x y R ↔ _ from model.2 x y]
    simp only [xb,yb,sub _ xb,sub _ yb,true_and]
  haveₛ⟨U,Q,ux,qx,range,_,edges⟩ := eb_relation_l Z source jx bx dx lx bx fx rx
  have wf : Wf_rel_d D Q := by
    apply wf_of_no_desc_l Z dc
    intro t ft bad
    haveₛ⟨s,sx,fs,desc⟩ := branches D Q dx qx ⟨t,ft,bad⟩
    haveₛ⟨v,fv,dv⟩ := loc.realize_desc_l Z source owner fx
      (fun n P E nw sp sub => (agree _ _ _ nw sp sub).symm) other bx rx sys.indices
      jx bx dx (fun u => (nodes u).mp) ux sx fs
      (fun i j u v succ iu jv => ((edges v u).mp (desc i j u v succ iu jv)).2.2)
    have mem : Wf_rel_d B R' := by
      intro P _ ne
      haveₛ⟨x,xp,min⟩ := KP.mem_minimal_exists_d k ne
      exact ⟨x,xp,fun y yp yx => min y yp ((read _ _).mp yx).2.2⟩
    exact wf_no_desc_l Z hw mem fv dv
  have lift E (em : M.mem E C₀) : ∃ u, M.mem u D ∧ Eb_value_d q u E := by
    haveₛ⟨a,f,P,fb,pb,ff,rep⟩ := bound _ em
    haveₛ⟨_,n,nw,fa,P',sp,ff'⟩ := rep.source_l Z family sys lim
    obtain rfl := ff'.domain_eq_l Z.1 ff
    have eye := (eb_space_iff_l k (source.finite_l k) nw).mpr sp
    haveₛ⟨u,key⟩ := I.total a f
    exact ⟨u,(nodes u).mpr ⟨a,rep.index_l Z sys lim,f,fb,key,n,nw,_,pb,fa,eye,
      ff.retarget_l (fun _ _ h => (rd_entry_transitive_l tr fb h).2)⟩,a,f,key,rep⟩
  intro P pm ne
  obtainₛ E from ne
  haveₛ⟨u,ud,eu⟩ := lift _ (pm _ hE)
  obtainₛ Z₀,cut := ⟪u ∈ D | ∃ E ∈ P, Eb_value_d(q,u,E)⟫
  haveₛ⟨v,vz,min⟩ := wf Z₀ (fun _ h => ((cut _).mp h).1) ⟨u,(cut _).mpr ⟨ud,E,hE,eu⟩⟩
  haveₛ⟨vd,H',hp,a,f,va,rep⟩ := (cut _).mp vz
  refine ⟨H',hp,fun E' ep eh => ?_⟩
  haveₛ⟨w,wd,b,g,wb,rep'⟩ := lift _ (pm _ ep)
  apply min w ((cut _).mpr ⟨wd,E',ep,b,g,wb,rep'⟩)
  haveₛ⟨_,aj,_,fb,va',_,_,_,_,_,_,ff⟩ := (nodes _).mp vd
  haveₛ⟨_,bj,_,gb,wb',_,_,_,_,_,_,fg⟩ := (nodes _).mp wd
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M va va'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M wb wb'
  exact (edges w v).mpr ⟨wd,vd,_,bj,_,gb,_,aj,_,fb,wb,va,
    (eb_edge_iff_l Z source family sys lim sub (fun a V av => (range _).mpr ⟨a,av⟩)
      cmp fg ff rep' rep).mpr eh⟩

end YesMetaZFC.SetTheory.LargeCardinal
