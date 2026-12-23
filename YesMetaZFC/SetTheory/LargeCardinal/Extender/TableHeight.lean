import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePredicate
import YesMetaZFC.SetTheory.Card.OrdinalImage

/-! # 有界支撑超幂不越出不可达秩层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y S j d f f' g g' P x y a b δ n z h H D p μ : M.Domain}
variable {E B B' Q s T U ξ a' K : M.Domain}

/-- 一个名字由支撑与原函数组成，像图上的函数性使它只能命名一个值。 -/
private set_predicate Ek_name_d / ek_name_m (j p y) in M :=
  ⟪∃ a f g D B, kpair0_sat_l(p,a,f) ∧ rd_entry0_sat_l(f,g,j) ∧ Fn0_d(D,B,g) ∧ rd_entry0_sat_l(a,y,g)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (lim : M.IsLimitOrdinal δ) (rank : V_d I δ X) (hered : H_d I δ X)
    (lift : Ek_lift_d k ω d μ X E Y j) (md : M.mem μ δ)
include lim rank hered lift md

/-- 对每个旧集合 T，把 j(T) 的名字限成 T 值函数。
支撑与函数的乘积在 X 中，故有严格小于 δ 的统一编号界。 -/
theoremₛ Ek_lift_d.small_l (tt : Rd_entry_d T U j) :
    ∃ ξ, M.mem ξ δ ∧ M.CardinalLessOrEqual I U ξ := by
  haveₛ⟨_,K,_,_,_,_,src,_,_,_,edge,_⟩ := lift.data
  haveₛ⟨b,crit,low⟩ := edge.critical
  have map := edge.map
  have tx := map.inject.1.input_mem_of_pairMember tt
  have hw := src.omega
  haveₛ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw μ
  have sx := ZF.v_fseq_mem_l I Z rank lim hw src.omega_mem (ZF.v_ordinal_mem_l I Z rank md) space
  haveₛ⟨Q,qx,prod⟩ := (src.algebra_l k).product _ _ src.finite.mem_l tx
  obtainₛ P,pow := ⟪𝒫(Q)⟫
  have px := v_power_mem_l I rank lim qx pow
  haveₛ⟨H,hx,pair⟩ := (src.algebra_l k).product _ _ sx px
  obtainₛ D,read := ⟪p ∈ H | ∃ y ∈ U, Ek_name_d(j,p,y)⟫
  have dx := v_subset_mem_l I rank hx (B := D) (fun _ h => ((read _).mp h).1)
  haveₛ⟨ξ,xd,size⟩ := ZF.hmem_size_l I Z ((hered _).mp dx)
  obtainₛ (point) h,fn,val := ⟪p ∈ D ↦ y ∈ U | y ∈ U ∧ Ek_name_d(j,p,y)⟫ using I
  case unique =>
    rintro p _ y z ⟨_,rep⟩ ⟨_,a',f',g',_,_,tag',ff',_,az⟩
    haveₛ⟨a,f,g,_,_,tag,ff,fg,ay⟩ := rep
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain rfl := map.inject.1.1.2 _ _ _ ff ff'
    exact (fn0_function_l k fg).1.2 _ _ _ ay az
  refine ⟨ξ,xd,ZF.ordinal_image_bound_l I Z (lim.1.mem xd) size fn ?_⟩
  intro y yu
  have yy := edge.target _ (map.inject.1.output_mem_of_pairMember tt) _ yu
  haveₛ⟨n,nw,a,inj,rep⟩ := (edge.hull.read y).mp yy
  haveₛ⟨f,_,⟨B,sp,ff⟩,g,fg,ay⟩ := rep.restrict_l Z hw edge.src map crit.image nw
    (inj.1.mono_target_l low) tt yu
  have ak := (space _).mpr ⟨n,nw,fn0_function_l k inj.1⟩
  have fp := (pow f).mpr (by
    intro p pf
    haveₛ⟨s,sb,x,xt,key⟩ := ff.1 _ pf
    have sk := (src.finite_l k _).mpr ⟨n,nw,fn0_function_l k ((sp _).mp sb)⟩
    exact (prod _).mpr ⟨s,sk,x,xt,key⟩)
  haveₛ⟨B',_,bb⟩ := map.inject.1.2.2 _ (src.space_mem_l Z nw sp)
  have gg : Fn0_d B' U g := by
    transferₛ from ff via map.delta using [bb,tt,fg,fn0_delta_l] reading fn0_sat_l
  haveₛ⟨p,tag⟩ := I.total a f
  have name : Ek_name_d j p y := ⟨a,f,g,B',U,tag,fg,gg,ay⟩
  have pd := (read p).mpr ⟨(pair _).mpr ⟨a,ak,f,fp,tag⟩,y,yu,name⟩
  exact ⟨p,pd,(val _ _).mpr ⟨pd,yu,name⟩⟩

/-- 每个目标元素都落在一个小传递集的像中，所以也属于原秩层。
反向只取序数，过渡图不降低序数，故目标已含 δ 以下全部序数。 -/
theoremₛ Ek_lift_d.height_l : M.MemberSubset Y X ∧ M.MemberSubset δ Y := by
  haveₛ⟨_,_,_,_,_,_,src,mx,my,ultra,edge,_⟩ := lift.data
  haveₛ⟨_,crit,_⟩ := edge.critical
  have co := edge.hull.cofinal_l Z src.omega edge.src edge.map crit.image
  constructor
  · intro y yy
    haveₛ⟨D,B,db,yb⟩ := co _ yy
    have dx := edge.map.inject.1.input_mem_of_pairMember db
    haveₛ⟨T,ξ,tc,xd,size⟩ := (hered _).mp dx
    have tx := (hered _).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ h => h) xd size)
    haveₛ⟨U,_,tu⟩ := edge.map.inject.1.2.2 _ tx
    have tr : M.TransitiveSet U := by
      transferₛ from tc.1 via edge.map.delta using [tu] reading Formula.satisfies_isTransitive_iff
    have bu : M.mem B U := by
      transferₛ from tc.2.1 via edge.map.delta using [db,tu] reading Formula.satisfies_mem_iff
    haveₛ⟨μ,md',bound⟩ := lift.small_l Z lim rank hered md tu
    exact (hered _).mpr (ZF.hmem_of_transitive_l I Z tr (tr _ bu _ yb) md' bound)
  intro a ad
  have hj := ultra.elementary_l Z mx.1 my.1
  exact hj.ordinal_mem_l Z src.omega src.transitive edge.target mx my (ZF.v_ordinal_mem_l I Z rank ad)
    (lim.1.mem ad)

end YesMetaZFC.SetTheory.LargeCardinal
