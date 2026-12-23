import YesMetaZFC.SetTheory.LargeCardinal.Extender.RelativeImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.MeasureLength
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NamePredicate
open scoped YesMetaZFC.Tactic.Slim

/-! # 截断表上的序数子集和有限复合
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j d d' f i x y a b r A V n z t H D D' : M.Domain}
variable {q p μ E B C s U W G K : M.Domain}

/-- 用全部坐标都落在 A 中的列表示 A 在 d 处的截面。一项列可读回每一位。 -/
set_predicate Ek_mark_d / ek_mark_m (ω d A X) in M :=
  ⟪∀ t, t ∈ X ↔ ∃ n ∈ ω, Fn0_d(n,d,t) ∧ Fn0_d(n,A,t)⟫

set_predicate Ek_section_d / ek_section_m (ω A d d' E) in M :=
  ⟪∃ X Y, rd_entry0_sat_l(X,Y,E) ∧ Ek_mark_d(ω,d,A,X) ∧ Ek_mark_d(ω,d',A,Y)⟫

theoremₛ Ek_section_d.comp_l (ext : Extensional M) (comp : Ek_comp_d E H G)
    (left : Ek_section_d ω A d d' E) (right : Ek_section_d ω A d' μ H) :
    Ek_section_d ω A d μ G := by
  haveₛ⟨X,B,xb,x,b⟩ := left
  haveₛ⟨C,Y,cy,c,y⟩ := right
  obtain rfl := ext.eq_of_same_members B C fun t => (b t).trans (c t).symm
  exact ⟨X,Y,(comp _ _).mpr ⟨B,xb,cy⟩,x,y⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ek_mark_d.cut_l (src : Ep_source_d I ω d K V R)
    (mark : Ek_mark_d ω d A X) (xv : M.mem X V) (cap : Ra_cut_d A d p) : M.mem p V := by
  apply src.coordinates_l Z xv
  · intro t i a tx ia
    haveₛ⟨_,_,fd,fa⟩ := (mark _).mp tx
    exact (ra_cut_iff_l.mp cap _).mpr ⟨(fd.bound_l ia).2,(fa.bound_l ia).2⟩
  intro a ap
  obtain ⟨ad,aa⟩ := cap.1 a ap
  haveₛ⟨z,_,zw⟩ := src.omega.1.1
  haveₛ⟨o,so,ow⟩ := src.omega.1.2 z zw
  obtainₛ t,fn,val := ⟪o ↦ a⟫ using I via ad
  have fd := fn0_of_function_l k fn
  have fa : Fn0_d o A t := fd.retarget_l fun i b ib => ((val _ _).mp ib).2.symm ▸ aa
  exact ⟨t,z,(mark _).mpr ⟨o,ow,fd,fa⟩,zw,(val _ _).mpr ⟨so.predecessor_mem,rfl⟩⟩

theoremₛ Ep_source_d.mark_l (src : Ep_source_d I ω d K V R)
    (pv : M.mem p V) (cap : Ra_cut_d A d p) :
    ∃ X, Ek_test_d ω d V X ∧ Ek_mark_d ω d A X := by
  haveₛ⟨X,xv,space⟩ := (src.sequences_l k).1 p pv
  have mark : Ek_mark_d ω d A X := by
    intro t
    refine (space _).trans ⟨?_,?_⟩
    · rintro ⟨n,nw,fn⟩
      have f := fn0_of_function_l k fn
      exact ⟨n,nw,f.mono_target_l fun a ap => (cap.1 a ap).1,
        f.mono_target_l fun a ap => (cap.1 a ap).2⟩
    rintro ⟨n,nw,fd,fa⟩
    exact ⟨n,nw,fn0_function_l k (fd.retarget_l fun i a ia =>
      cap.2 a (fd.bound_l ia).2 (fa.bound_l ia).2)⟩
  exact ⟨X,⟨xv,fun t tx => by
    haveₛ⟨n,nw,f,_⟩ := (mark t).mp tx
    exact ⟨n,nw,f⟩⟩,mark⟩

variable {K' : M.Domain}

/-- 逐元数传递 dⁿ 上的截面等式。这里只用有界初等性，
不需要将整个有限列空间的定义当成无界公式传递。 -/
theoremₛ Ex_derived_d.section_l (src : Ep_source_d I ω d K V R)
    (space : Fseq_space_d I ω d' K') (map : Ra_delta_map_d k V W j)
    (db : Rd_entry_d d b j) (low : M.MemberSubset d' b)
    (pv : M.mem p V) (cap : Ra_cut_d A d p) (pq : Rd_entry_d p q j)
    (agree : ∀ a, M.mem a d' → (M.mem a q ↔ M.mem a A))
    (table : Ek_table_d ω d d' V U E) (image : Ex_derived_d j K' E) :
    Ek_section_d ω A d d' E := by
  haveₛ⟨X,x,mark⟩ := src.mark_l Z pv cap
  haveₛ⟨Y,xy⟩ := table.total_l x
  haveₛ⟨H,xh,spec⟩ := image X Y xy
  have at' n (nw : M.mem n ω) t (fd : Fn0_d n d' t) : M.mem t Y ↔ Fn0_d n A t := by
    haveₛ⟨D,D',_,sp,dd,sp'⟩ := (src.generated_source_l Z).spaces_l Z src.omega map db nw
    have first : Eg_power_d D p n X := by
      intro s sd
      have ds := (sp s).mp sd
      constructor
      · intro sx
        haveₛ⟨r,_,rs,as'⟩ := (mark _).mp sx
        obtain rfl := ds.domain_eq_l Z.1 rs
        exact ds.retarget_l fun i a ia => cap.2 a (ds.bound_l ia).2 (as'.bound_l ia).2
      intro fp
      exact (mark _).mpr ⟨n,nw,ds,fp.mono_target_l fun a ap => (cap.1 a ap).2⟩
    have nn := map.natural_l Z src.omega src.transitive nw (src.transitive _ src.omega_mem _ nw)
    have second : Eg_power_d D' q n H := by
      transferₛ from first via map.delta using [dd,pq,nn,xh,eg_power_delta_l] reading eg_power_sat_l
    have tk := (space _).mpr ⟨n,nw,fn0_function_l k fd⟩
    rw [spec,and_iff_right tk,second _ ((sp' t).mpr (fd.mono_target_l low))]
    exact ⟨fun f => f.retarget_l fun i a ia => (agree _ (fd.bound_l ia).2).mp (f.bound_l ia).2,
      fun f => f.retarget_l fun i a ia => (agree _ (fd.bound_l ia).2).mpr (f.bound_l ia).2⟩
  refine ⟨X,Y,xy,mark,fun t => ⟨fun ty => ?_,?_⟩⟩
  · haveₛ⟨n,nw,fd⟩ := (table.read_l xy).2.2 t ty
    exact ⟨n,nw,fd,(at' _ nw _ fd).mp ty⟩
  rintro ⟨n,nw,fd,fa⟩
  exact (at' _ nw _ fd).mpr fa

end YesMetaZFC.SetTheory.LargeCardinal
