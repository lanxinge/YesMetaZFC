import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.DegreeData
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.GradeCriterion

/-! # 无下降正次数直极限的闭合与生成性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i x y a b r A V n z t : M.Domain}
variable {h H D q p u w β η m E B Q s U W G ρ σ τ θ K C : M.Domain}
variable {l : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (hw : M.IsOmega ω) (path : Ild_path_d k ω G H P m)
include hw path

theoremₛ Ild_path_d.limit_l (row : Ild_row_d k ω H P m i X A f c R θ D ρ) :
    M.IsLimitOrdinal ρ := by
  haveₛ⟨_,_,_,_,_,_,sy,_⟩ := sys.leg row.1
  haveₛ⟨y,yy⟩ := sy.1.2.1
  haveₛ⟨_,_,_,_,_,_,leg,edge,_⟩ := sys.later row.1 y yy
  haveₛ⟨_,_,_,_,_,later⟩ := sys.row_l Z hw row.2.2.2.unfold_l.1 leg
  exact ((path (.inr rfl) row later edge).upper rfl).1

/-- 若末行在极限越界，则在某个投射始终按对象取像的站，
任何参数都不能生成该站。只需考察这一站，无须预设每站健全。 -/
theoremₛ Ild_path_d.failure_l (jump : Ild_jump_d k ω G H P m) :
    ∃ i X A f c R θ D ρ, ∃ src : Ild_row_d k ω H P m i X A f c R θ D ρ,
      M.mem ρ θ ∧ Ild_aligned_d k ω G H P m i ρ ∧
      ∀ p, M.mem p X → ¬ Rp_row_gen_d k ω θ m ρ src.2.1 p := by
  haveₛ⟨i,X,A,f,c,R,θ,D,ρ,src,rt,align,_,gain⟩ := jump.gain_l Z sys hw
  refine ⟨i,X,A,f,c,R,θ,D,ρ,src,rt,align,fun p px gen => ?_⟩
  haveₛ⟨t,U,C,g,u,Q,γ,E,σ,j,q,W,row,edge,_,pq,hit⟩ := gain _ px
  have names := ((path (.inr rfl) src row edge).upper rfl).2.2 _ _ pq gen
  haveₛ⟨_,ou,lu⟩ := (sys.leg row.1).1
  have qu := (sys.arrow_l Z src row edge).inject.1.output_mem_of_pairMember pq
  have og := (row.2.2.1.nonempty_limit_l Z ou lu qu).1
  exact names.missing_l Z hw og row.2.1 (ja_value_trans_l K lu) (ja_value_closed_l K ou lu).1
    row.2.2.1 row.2.2.2 (path.limit_l Z sys hw row) (row.2.2.2.bound_subset_l row.2.2.1 og) W hit

/-- 只要起点的参数送到所有站，极限就没有上述越界。 -/
theoremₛ Ild_path_d.no_jump_l (names : Ild_named_d k ω H P m y) :
    ¬ Ild_jump_d k ω G H P m := by
  intro jump
  haveₛ⟨_,_,_,_,_,_,_,_,_,row,_,_,no⟩ := path.failure_l Z sys hw jump
  haveₛ⟨p,py,gen⟩ := names row
  exact no p ((row.1.2.1 _).mpr ⟨y,py⟩) gen
end

section
variable {l : M.Models KP}

theoremₛ Ild_path_d.stable_l (path : Ild_path_d l ω G H P m) (nm : M.mem n m ∨ n = m) :
    Ild_stable_d l ω G H P n :=
  fun _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge => (path nm src row edge).move

theoremₛ Ild_path_d.objects_l (path : Ild_path_d l ω G H P m) (nm : M.mem n m) :
    Ild_objects_d l ω G H P n :=
  fun _ _ _ _ _ _ _ _ _ src _ _ _ _ _ _ _ _ _ _ row edge => (path (.inl nm) src row edge).lower nm

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (path : Ild_path_d k ω G H P m)
include path

/-- 从起点的一份名字同时得到所有站上相容的名字。 -/
theoremₛ Ild_path_d.named_l (src : Ild_row_d k ω H P m i X A f c R θ D ρ)
    (root : ∀ t g, Rd_entry_d t g H → ∃ j, It_map_d G i t j)
    (py : Rd_entry_d p y f) (gen : Rp_row_gen_d k ω θ m ρ src.2.1 p) :
    Ild_named_d k ω H P m y := by
  intro t U C g u Q γ V σ row
  haveₛ⟨j,edge⟩ := root _ _ row.1.1
  have px := (src.1.2.1 _).mpr ⟨y,py⟩
  haveₛ⟨q,_,pq⟩ := (sys.arrow_l Z src row edge).inject.1.2.2 _ px
  exact ⟨q,sys.commutes_l Z src.1 row.1 edge pq py,
    ((path (.inr rfl) src row edge).upper rfl).2.2 _ _ pq gen⟩

/-- 低级用逐参数的缺失反射，末级只用一份生成参数。
这两个判据均不涉及尚未计算的极限投射。 -/
theoremₛ Ild_path_d.chain_l (hw : M.IsOmega ω) (names : Ild_named_d k ω H P m y) :
    Ild_chain_d k ω G H P m := by
  intro n nm
  refine ⟨path.stable_l nm,?_,?_⟩
  · rcases nm with lt | rfl
    · exact (path.objects_l lt).no_jump_l Z sys hw
    exact path.no_jump_l Z sys hw names
  intro lt i X A f c R θ D ρ src t U C g u Q γ V σ j row edge
  have lx := (sys.leg src.1).1
  have lu := (sys.leg row.1).1
  exact Ild_query_d.of_blocks_l Z hw lx lu (lx.closed_l K) (lu.closed_l K)
    src.2.1 row.2.1 (sys.row_bound_l Z src) (sys.row_bound_l Z row)
    (sys.arrow_l Z src row edge).inject.1 (path nm src row edge).blocks
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (hw : M.IsOmega ω) (path : Ild_path_d k ω G H P m)
    (sy : Spred_d I e Y B S) (ht : Ra_height_d β Y)
    (tower : Ild_tower_d k ω H P m e Y β)
include hw path sy ht tower

/-- 末级投射的每个元素在后站来自更大低序数之下。
把该序数沿交换三角形送到极限，便得到逐点像的上确界。 -/
theoremₛ Ild_path_d.sup_l (src : Ild_row_d k ω H P m i X A f c R θ D ρ)
    (dst : Rth_level_d k ω e Y β m E τ) : Ra_image_union_d f ρ τ := by
  haveₛ⟨_,oy,ly⟩ := sys.level
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ob := (ht.nonempty_limit_l Z oy ly yy).1
  have exact' := (tower _ (.inr rfl) _ _ dst).2.1
  intro z
  constructor
  · intro zt
    haveₛ⟨t,U,C,g,j,w,leg,edge,wz⟩ := sys.later src.1 z (dst.bound_subset_l ht ob _ zt)
    haveₛ⟨u,Q,γ,V,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 leg
    have ws := (exact' _ _ _ _ _ _ _ _ _ row _ _ wz).1.mpr zt
    have upper := (path (.inr rfl) src row edge).upper rfl
    haveₛ⟨a,ar,b,ab,wb⟩ := (upper.2.1 _).mp ws
    haveₛ⟨y,ay,by'⟩ := sys.common_l Z src.1 leg edge ab
    have map := (sys.elementary_l Z leg row.2.1 sy).s0_l I
    exact ⟨a,ar,y,ay,(map.mem_l k row.2.1 sy wz by').mp wb⟩
  rintro ⟨a,ar,y,ay,zy⟩
  have yt := (exact' _ _ _ _ _ _ _ _ _ src _ _ ay).1.mp ar
  exact (dst.unfold_l.2.1.ordinal_l ob).transitive _ yt _ zy

/-- 投影在任意一行的单表存在块上初等。 -/
theoremₛ Ild_path_d.blocks_l (nm : M.mem n m ∨ n = m)
    (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (dst : Rth_level_d k ω e Y β n E τ) : Rg_map_d src.2.1 sy D ρ E τ f := by
  haveₛ⟨_,oy,ly⟩ := sys.level
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ob := (ht.nonempty_limit_l Z oy ly yy).1
  have exact' := (tower _ nm _ _ dst).2.1
  apply (sys.blocks_l Z hw ob sy dst exact' (path.stable_l nm) src).mpr
  intro t U C g u Q γ V σ j row edge r ψ s1 hc x y xy
  exact (path nm src row edge).blocks s1 hc xy

/-- 首行的名字用一级初等性，后继行的名字恰用前一行的存在块。
该论证适用于模型内部任意行，不需要沿外部自然数逐次展开公式。 -/
theoremₛ Ild_path_d.pure_l (sub : M.MemberSubset s m) (leg : Ild_leg_d H P i X A f)
    (sx : Spred_d I c X A R) (hx : Ra_height_d θ X)
    {kind tgt : Ru_kind M} (src : Ru_at_d k ω c X θ s kind)
    (dst : Ru_at_d k ω e Y β s tgt) : Rp_map_d sx sy kind tgt f := by
  have map := sys.elementary_l Z leg sx sy
  cases kind with
  | one =>
    change Num_d 0 s at src
    cases tgt with
    | one => exact map.pure_l
    | step _ _ _ _ => exact (src _ dst.2.1.predecessor_mem).elim
  | step η n D ρ =>
    obtain ⟨eq,su,left⟩ := src
    subst η
    cases tgt with
    | one =>
      change Num_d 0 s at dst
      exact (dst _ su.predecessor_mem).elim
    | step _ r E τ =>
      obtain ⟨rfl,su',right⟩ := dst
      obtain rfl := su.predecessor_eq Z.1 (hw.members_areOrdinals k _ left.unfold_l.1) su'
      have row : Ild_row_d k ω H P n i X A f c R θ D ρ := ⟨leg,sx,hx,left⟩
      haveₛ⟨_,oa,lx⟩ := (sys.leg leg).1
      haveₛ⟨_,oy,ly⟩ := sys.level
      haveₛ⟨_,yy⟩ := sy.1.2.1
      have ob := (ht.nonempty_limit_l Z oy ly yy).1
      exact Rg_map_d.pure_l Z sx sy (ja_value_trans_l K lx) (ja_value_trans_l K ly)
        (ja_value_closed_l K oa lx).1 (ja_value_closed_l K oy ly).1
        (sys.row_bound_l Z row) (right.bound_subset_l ht ob) map.inject.1
        (path.blocks_l Z sys hw sy ht tower (.inl (sub _ su.predecessor_mem)) row right)

/-- 只需在指定站以上为参数找到相容的生成代表。行号允许严格小于末行，
以便在下一次超幂时仍可命名前一行的理论输入。 -/
theoremₛ Ild_path_d.named_limit_l (mw : M.mem m ω) (nm : M.mem n m ∨ n = m)
    (start : Ild_leg_d H P i X A f) (dst : Rth_level_d k ω e Y β n E τ)
    (given : ∀ ⦃t U C g u Q γ V σ j⦄, ∀ row : Ild_row_d k ω H P n t U C g u Q γ V σ,
      It_map_d G i t j → ∃ q, Rd_entry_d q y g ∧ Rp_row_gen_d k ω γ n σ row.2.1 q) :
    Rp_row_gen_d k ω β n τ sy y := by
  haveₛ⟨tgt,tag⟩ := dst.kind_l
  haveₛ⟨_,_,ly⟩ := sys.level
  have sub : M.MemberSubset n m :=
    nm.elim ((hw.members_areOrdinals k _ mw).transitive n) (fun eq _ h => eq ▸ h)
  have exact' := (tower _ nm _ _ dst).2.1
  refine ⟨tgt,tag,fun z zy => ?_⟩
  haveₛ⟨t,U,C,g,j,w,leg,edge,wz⟩ := sys.later start z zy
  haveₛ⟨u,Q,γ,V,σ,row⟩ := sys.row_l Z hw dst.unfold_l.1 leg
  haveₛ⟨_,ou,lu⟩ := (sys.leg leg).1
  haveₛ⟨q,qy,kind,at',names⟩ := given row edge
  have map := sys.elementary_l Z leg row.2.1 sy
  have wx := map.inject.1.input_mem_of_pairMember wz
  exact (names _ wx).image_l Z hw row.2.1 sy (ja_value_trans_l K lu) (ja_value_trans_l K ly)
    (ja_value_closed_l K ou lu).1 (map.s0_l I)
    (path.pure_l Z sys hw sy ht tower sub leg row.2.1 row.2.2.1 at' tag)
    (fun _ _ h ab => (exact' _ _ _ _ _ _ _ _ _ row _ _ ab).1.mp h) qy wz

/-- 任取极限中的新元素，在含它和给定参数的一个后站取单值名字。
名字的序数集可以随元素改变，生成参数则始终是同一个像。 -/
theoremₛ Ild_path_d.generation_l
    (src : Ild_row_d k ω H P m i X A f c R θ D ρ)
    (dst : Rth_level_d k ω e Y β m E τ) (py : Rd_entry_d p y f)
    (gen : Rp_row_gen_d k ω θ m ρ src.2.1 p) : Rp_row_gen_d k ω β m τ sy y := by
  have px := (src.1.2.1 _).mpr ⟨y,py⟩
  refine path.named_limit_l Z sys hw sy ht tower src.2.2.2.unfold_l.1 (.inr rfl) src.1 dst ?_
  intro t U C g u Q γ V σ j row edge
  haveₛ⟨q,_,pq⟩ := (sys.arrow_l Z src row edge).inject.1.2.2 _ px
  exact ⟨q,sys.commutes_l Z src.1 row.1 edge pq py,
    ((path (.inr rfl) src row edge).upper rfl).2.2 _ _ pq gen⟩

/-- 站间无下降箭头的全部逐行性质由极限投影继承。
尤其下次再取极限时，低级的缺表反射和末行的生成性仍可使用。 -/
theoremₛ Ild_path_d.closed_l (leg : Ild_leg_d H P i X A f)
    (sx : Spred_d I c X A R) (hx : Ra_height_d θ X) :
    Ild_degree_d k ω m θ β f sx sy := by
  intro n D ρ E τ nm lev dst
  have src : Ild_row_d k ω H P n i X A f c R θ D ρ := ⟨leg,sx,hx,lev⟩
  haveₛ⟨tabs,exact',_⟩ := tower n nm _ _ dst
  refine ⟨exact' _ _ _ _ _ _ _ _ _ src,path.blocks_l Z sys hw sy ht tower nm src dst,
    fun lt => sys.object_l Z hw sy ht dst tabs exact' (path.objects_l lt) src,?_⟩
  rintro rfl
  exact ⟨path.limit_l Z sys hw src,path.sup_l Z sys hw sy ht tower src dst,
    fun _ _ => path.generation_l Z sys hw sy ht tower src dst⟩

omit tower in
/-- 只从起点的一份参数出发完成所有行。结论同时给出全部投影、
包括投射以上的整表反射，以及下一步所用的一个实际生成参数。 -/
theoremₛ Ild_path_d.iterate_l (wy : M.mem ω Y)
    (src : Ild_row_d k ω H P m i X A f c R θ D ρ)
    (root : ∀ t g, Rd_entry_d t g H → ∃ j, It_map_d G i t j)
    (px : M.mem p X) (gen : Rp_row_gen_d k ω θ m ρ src.2.1 p) :
    Ild_tower_d k ω H P m e Y β ∧
    (∀ t U C g u Q γ, Ild_leg_d H P t U C g → ∀ su : Spred_d I u U C Q,
      Ra_height_d γ U → Ild_degree_d k ω m γ β g su sy) ∧
    ∃ E τ y, Rth_level_d k ω e Y β m E τ ∧ Rd_entry_d p y f ∧ Rp_row_gen_d k ω β m τ sy y := by
  haveₛ⟨y,py⟩ := (src.1.2.1 _).mp px
  have names := path.named_l Z sys src root py gen
  have mw := src.2.2.2.unfold_l.1
  have tower := sys.hierarchy_l Z hw mw sy ht wy (path.chain_l Z sys hw names)
  haveₛ⟨_,oy,ly⟩ := sys.level
  have ob := (ht.nonempty_limit_l Z oy ly wy).1
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y m mw
  exact ⟨tower,fun _ _ _ _ _ _ _ leg => path.closed_l Z sys hw sy ht tower leg,
    E,τ,y,dst,py,path.generation_l Z sys hw sy ht tower src dst py gen⟩

end YesMetaZFC.SetTheory.LargeCardinal
