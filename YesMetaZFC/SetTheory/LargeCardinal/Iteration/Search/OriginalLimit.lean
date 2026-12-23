import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.ShortBranch

/-! # 由整枝的原极限得到短分支回收判据

只在共尾子系统上限制投影，商集合、商关系和原同构都保留。
由此在纯隶属语言中从整枝的坍塌直接构造搜索的解。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P i x y a b r A V z t h : M.Domain}
variable {H D F F' q p u v α E B C J L Q s T U W G N X' r' : M.Domain}
variable {F₀ Q π q' O K : M.Domain}

section
variable (full : It_system_d B L O G A p h t) (tail : It_system_d U K O G X π F r)
    (sub : M.MemberSubset U B)
include full tail sub

/-- 只换代表，不换商集合或商上的关系。 -/
theoremₛ It_system_d.cofinal_limit_l (k : M.Models KP) (lim : Di_limit_d A p h t q C S)
    (co : ∀ i, M.mem i B → ∃ j, M.mem j U ∧ Rd_entry_d i j L) :
    ∃ q', Di_limit_d X π F r q' C S ∧
      ∀ x y, Rd_entry_d x y q' ↔ M.mem x X ∧ Rd_entry_d x y q := by
  have rows := full.toIt_rows_d
  have inc := tail.subrows_l rows sub
  have large := full.system
  have small := tail.system
  have tag {x i} (xi : Rd_entry_d x i π) : Rd_entry_d x i p := by
    haveₛ⟨a,key,_⟩ := tail.tags.label_l xi
    exact (full.tags.index _ _ _ key).mpr (inc _ (small.index.bound_l xi).1)
  have lift {x y} (xy : Rd_entry_d x y F) : Rd_entry_d x y h :=
    (tail.arrow_iff_l rows sub (small.bound _ _ xy).1 (small.bound _ _ xy).2).mp xy
  haveₛ⟨q',res⟩ := res0_exists_l k q X C
  have read := (res0_restriction_l k lim.projection res).2
  have fn : Fn0_d X C q' := by
    refine ⟨res.2.1,?_,?_⟩
    · intro x xx
      haveₛ⟨b,bc,xb⟩ := lim.projection.2.1 x (inc _ xx)
      exact ⟨b,bc,(read _ _).mpr ⟨xx,xb⟩⟩
    · intro x xx a ac b bc xa xb
      exact lim.projection.2.2 _ (inc _ xx) _ ac _ bc ((read _ _).mp xa).2 ((read _ _).mp xb).2
  refine ⟨q',⟨fn,?_,?_,?_,lim.bounded,lim.graph⟩,read⟩
  · intro b
    refine ⟨?_,fun ⟨x,xb⟩ => (fn.bound_l xb).2⟩
    intro bc
    haveₛ⟨x,xb⟩ := (lim.range b).mp bc
    haveₛ⟨i,ib,xi⟩ := large.index.2.1 _ (lim.projection.bound_l xb).1
    haveₛ⟨j,ju,ij⟩ := co _ ib
    haveₛ⟨y,yj,xy⟩ := large.total _ _ _ xi ij
    haveₛ⟨a,_,ya⟩ := lim.projection.2.1 _ (large.index.bound_l yj).1
    exact ⟨y,(read _ _).mpr ⟨(tail.row_l rows yj).mpr ju,(lim.commute_l large xy xb ya).symm ▸ ya⟩⟩
  · intro x y a b xa yb
    obtain ⟨xx,xa⟩ := (read _ _).mp xa
    obtain ⟨yx,yb⟩ := (read _ _).mp yb
    refine (lim.kernel _ _ _ _ xa yb).trans ⟨?_,?_⟩
    · intro same
      haveₛ⟨i,u,v,ui,vi,xu,yv⟩ := small.common_l xx yx
      have eq := (large.eq_at_l (tag ui) (tag vi)).mp
        (large.eq_trans_l ⟨u,large.identity _ (inc _ (small.bound _ _ xu).2),lift xu⟩
          (large.eq_trans_l same ⟨v,lift yv,large.identity _ (inc _ (small.bound _ _ yv).2)⟩))
      exact ⟨v,eq ▸ xu,yv⟩
    · rintro ⟨z,xz,yz⟩
      exact ⟨z,lift xz,lift yz⟩
  · intro x y a b xa yb
    obtain ⟨xx,xa⟩ := (read _ _).mp xa
    obtain ⟨yx,yb⟩ := (read _ _).mp yb
    haveₛ⟨i,u,v,ui,vi,xu,yv⟩ := small.common_l xx yx
    exact (lim.relation _ _ _ _ xa yb).trans
      ((large.rel_at_l (tag ui) (tag vi) (lift xu) (lift yv)).trans
        ((tail.local_iff_l rows sub (.inl (small.index.bound_l ui).1)).trans
          (small.rel_at_l ui vi xu yv).symm))

end

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : Itb_tail_d I α T J O G) (tail : Itp_after_d α T i j J)
    (branch : It_branch_d α T B) (jb : M.mem j B)
    (ord : ∀ u v, Rd_entry_d u v K ↔ M.mem u B ∧ M.mem v B ∧ Rd_entry_d u v T)
    (full : It_system_d B K O G X π F r) (lim : Di_limit_d X π F r q C S)
include diag tail branch jb ord full lim

/-- 原枝的商已经给定。搜索时截掉指定边以前的节点，
保留原商上的同一个向下闭初段、同构、谓词和全部指定值。 -/
theoremₛ Itp_after_d.match_l (names : It_tag_d J O A p t)
    (seg : Itb_segment_d A C S Y q P Q L H V f) :
    ∃ U K' X' π' F' r' q', Itb_cut_d T J B U K' ∧ It_system_d U K' O G X' π' F' r' ∧
      (∀ i, M.mem i α → ∃ x j, Rd_entry_d x j π' ∧ (i = j ∨ M.mem i j)) ∧
      Di_limit_d X' π' F' r' q' C S ∧ (∀ x y, Rd_entry_d x y q' ↔ M.mem x X' ∧ Rd_entry_d x y q) ∧
      Itb_segment_d A C S Y q' P Q L H V f := by
  haveₛ⟨U,K',cut,order⟩ := itb_cut_l k diag.tree branch J
  haveₛ⟨X',π',F',r',sys⟩ := diag.system_l k cut order
  have sub : M.MemberSubset U B := fun _ h => ((cut.nodes _).mp h).2
  have co x (xa : M.mem x α) : ∃ u, M.mem u U ∧ (x = u ∨ M.mem x u) := by
    haveₛ⟨u,⟨_,ub,xu⟩,_,_,ju⟩ := branch.front_directed_l Z diag.tree x j xa (branch.subset _ jb)
    have uj := (tail.read u).mpr (.inr (branch.forward_l diag.tree jb ub ju))
    exact ⟨u,(cut.nodes _).mpr ⟨uj,ub⟩,xu⟩
  have late x (xb : M.mem x B) : ∃ u, M.mem u U ∧ Rd_entry_d x u K := by
    haveₛ⟨u,uu,xu⟩ := co x (branch.subset _ xb)
    exact ⟨u,uu,(ord _ _).mpr ⟨xb,sub _ uu,branch.forward_l diag.tree xb (sub _ uu) xu⟩⟩
  haveₛ⟨q',new,read⟩ := full.cofinal_limit_l sys sub k lim late
  refine ⟨U,K',X',π',F',r',q',cut,sys,?_,new,read,
    seg.sub,seg.down,seg.iso,fun {_ _ _} xu => seg.predicate ((read _ _).mp xu).2,
    fun {_ _} xu => seg.cover ((read _ _).mp xu).2,?_⟩
  · intro x xa
    haveₛ⟨u,uu,xu⟩ := co x xa
    haveₛ⟨c,uc⟩ := (diag.links.model_domain _).mp (branch.subset _ (sub _ uu))
    haveₛ⟨W,R,mw⟩ := diag.links.models _ _ uc
    haveₛ⟨z,zw⟩ := mw.2.1
    haveₛ⟨s,key⟩ := I.total u z
    have sx := (sys.tags.nodes _).mpr ⟨u,z,uu,key,c,W,R,uc,mw.1,zw⟩
    exact ⟨s,u,(sys.tags.index _ _ _ key).mpr sx,xu⟩
  · intro x y xa yy xy
    haveₛ⟨u,xu,uy⟩ := seg.mark xa yy xy
    haveₛ⟨v,z,vj,key,at'⟩ := (names.nodes _).mp xa
    have vb := (full.tags.projection.bound_l ((full.tags.index _ _ _ key).mpr
      (lim.projection.bound_l xu).1)).2
    have xx := (sys.tags.nodes x).mpr ⟨v,z,(cut.nodes _).mpr ⟨vj,vb⟩,key,at'⟩
    exact ⟨u,(read _ _).mpr ⟨xx,xu⟩,uy⟩

end

section
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (tn : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP)
variable (solve : Lr_choices_d N) (al : M.mem α N) (nt : M.mem T N)
    (on : M.mem O N) (gn : M.mem G N) (yn : M.mem Y N)
include tn l solve al nt on gn yn

/-- 整枝商的投影和坍塌决定起点图的每一个值。
可在截出的共尾子系统中原样读取，所以回收的恰是原枝的起点图。 -/
theoremₛ Itp_edge_d.from_limit_l (step : Itp_edge_d k ω T O G R P i j V D W E h d L F)
    (pn : M.mem P N) (qn : M.mem Q N) (gen : Ra_generated_d k ω D V d a)
    (branch : It_branch_d α T B) (jb : M.mem j B)
    (ord : ∀ u v, Rd_entry_d u v K ↔ M.mem u B ∧ M.mem v B ∧ Rd_entry_d u v T)
    (full : It_system_d B K O G X π F₀ r) (lim : Di_limit_d X π F₀ r q C S)
    (iso : Wc_iso_d C S Y f) (target : Ra_level_d Q Y) (sub : M.MemberSubset Q Y)
    (arrows : ∀ ⦃J⦄, Itp_after_d α T i j J → Itp_maps_d k J O G P)
    (label : ∀ ⦃x u y⦄, Rd_entry_d x u q → Rd_entry_d u y f → (M.mem x P ↔ M.mem y Q)) :
    Itp_overlap_d k ω T O G R P ∨
      (∃ g, M.mem g N ∧ Spred_s1_emb_d I V D Y Q g ∧
        ∀ x s z y, KPair_d M s i x → Rd_entry_d s z q → Rd_entry_d z y f → Rd_entry_d x y g) ∧
      (M.mem B N ∨ Itp_pad_fork_d k ω T O G R P ∨ Itp_repeat_d k ω T O G R P) := by
  have graph := tree.diagram
  have ib := branch.down _ _ (graph.map_bound_l Z step.map) jb
  have av : M.mem a V := by
    haveₛ⟨_,_,_,_,_,_,_,seed,hull⟩ := gen
    exact hull.1 a ((seed a).mpr (.inr rfl))
  haveₛ⟨s,tag⟩ := I.total i a
  have sx := (full.tags.nodes _).mpr ⟨i,a,ib,tag,(step.source.domain _).mp av⟩
  haveₛ⟨z,zc,sz⟩ := lim.projection.2.1 _ sx
  haveₛ⟨b,by',zb⟩ := iso.function.2.1 _ zc
  haveₛ⟨J,A,p,r',t,s',H,_,_,_,tail,rows,tag',mark,search⟩ :=
    step.short_l CM tree models tn ne l solve al nt on gn yn pn qn gen target sub by'
  obtain rfl := I.unique tag tag'
  have diag := (graph.atomic_l Z tree.omega).tail_l k tail.sub
  have maps := arrows tail
  have seg : Itb_segment_d A C S Y q P Q A H C f := by
    refine ⟨fun _ h => h,fun {_ _} uv _ => (lim.bounded _ _ uv).1,iso,
      label,
      fun {_ _} xu _ => (lim.projection.bound_l xu).2,?_⟩
    intro x y _ _ xy
    obtain ⟨rfl,rfl⟩ := (mark _ _).mp xy
    exact ⟨z,sz,zb⟩
  haveₛ⟨U,K',X',π',F',r₁,q',cut,sys,cf,limit,read,part⟩ :=
    tail.match_l Z diag branch jb ord full lim rows.tags seg
  have ans : Itb_match_d α T J O G A Y P Q A H B :=
    ⟨branch,U,K',X',π',F',r₁,q',C,S,C,f,cut,sys,cf,limit,part⟩
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro disjoint
  haveₛ⟨⟨g,inside,emb,ab,last⟩,result⟩ := (search maps B ans).resolve_left disjoint
  have iu := (cut.nodes _).mpr ⟨tail.start,ib⟩
  haveₛ⟨g',leg⟩ := part.leg_l k sys limit iu step.source
  have actual : Itp_last_d T J O G A Y P Q H B i V D g' :=
    ⟨U,K',X',π',F',r₁,q',C,S,f,cut,sys,limit,part,leg⟩
  have value x s z y (key : KPair_d M s i x) (sz : Rd_entry_d s z q) (zy : Rd_entry_d z y f) :
      Rd_entry_d x y g' := by
    have ax := full.tags.at_l (lim.projection.bound_l sz).1 key
    have sx' := (sys.tags.nodes _).mpr ⟨i,x,iu,key,ax⟩
    exact (leg.read _ _).mpr ⟨(step.source.domain _).mpr ax,s,sx',key,z,(read _ _).mpr ⟨sx',sz⟩,zy⟩
  haveₛ⟨_,crit,_⟩ := step.action.critical
  have fix := (step.below_l CM tree models tail).resolve_left disjoint
  obtain rfl := last.agree_l Z tree.omega diag maps target sub crit.ordinal.transitive gen fix
    actual ab (value _ _ _ _ tag sz zb)
  exact ⟨⟨g,inside,emb,value⟩,result⟩

end

end YesMetaZFC.SetTheory.LargeCardinal
