import YesMetaZFC.SetTheory.Pmax.Hull.TreeFamily
import YesMetaZFC.SetTheory.Pmax.Prep.Semiproper
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding

section _merged_0_SynchronizedCollapse
/-! # 共同低片段给出两个实际传递坍塌的同步 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在成员封闭的子载体上，两个传递坍塌给出同一函数值。 -/
private theorem mh_collapse_agree_l (Z : M.Models ZF) {X Y A B f g : M.Domain}
    (small : Mc_map_d X A f) (large : Mc_map_d Y B g) (trA : M.TransitiveSet A) (trB : M.TransitiveSet B)
    (down : ∀ a, M.mem a X → ∀ z, M.mem z a → M.mem z Y → M.mem z X)
    (incl : M.MemberSubset X Y) : ∀ a u, Rd_entry_d a u f → Rd_entry_d a u g := by
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => g),fun _ => f⟩
  let φ : UnarySchema 2 := {code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (rd_entry0_m (.bound 1) .newest (.bound 3)))}
  have sat a : φ.denote ρ a ↔ ∀ u, Rd_entry_d a u f → Rd_entry_d a u g := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,rd_entry0_sat_l Z.1]
    rfl
  intro a
  apply (sat a).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ a)
  intro a ih
  apply (sat a).mpr
  intro u au
  have aX := (small.function.bound_l au).1
  obtain_dep ⟨v,_,av⟩ := large.function.2.1 a (incl a aX)
  have eq : u = v := Z.1.eq_of_same_members u v fun y => by
    constructor
    · intro yu
      obtain_dep ⟨z,zf⟩ := small.onto y (trA u (small.function.bound_l au).2 y yu)
      have za := (small.member z a y u zf au).mpr yu
      exact (large.member z a y v ((sat z).mp (ih z za) y zf) av).mp za
    · intro yv
      obtain_dep ⟨z,zg⟩ := large.onto y (trB v (large.function.bound_l av).2 y yv)
      have za := (large.member z a y v zg av).mpr yv
      have zX := down a aX z za (large.function.bound_l zg).1
      obtain_dep ⟨w,_,zf⟩ := small.function.2.1 z zX
      have e := (fn0_function_l (ZF.modelsKP Z) large.function).1.2 z w y ((sat z).mp (ih z za) w zf) zg
      exact e ▸ (small.member z a w u zf au).mp za
  exact eq.symm ▸ av

/-- 初始壳在 C 上的旧迹与扩壳在 K 上的坍塌同时实现。小坍塌正是大坍塌对 C 的值，
    并保留两条回到原载体的实际初等图。 -/
theorem mh_synchronized_collapse_l {ω H c R B d S Y e V C a T K b U : M.Domain}
    (hw : M.IsOmega ω) (outer : Smem_d I c H R) (trH : M.TransitiveSet H)
    (low : Smem_d I a C T) (trC : M.TransitiveSet C)
    (high : Smem_d I b K U) (trK : M.TransitiveSet K)
    (small : Ssub_d I c d H R B S) (es : Selem_d I ω c d)
    (large : Ssub_d I c e H R Y V) (el : Selem_d I ω c e)
    (incl : M.MemberSubset B Y) (trace : ∀ x, M.mem x C → (M.mem x Y ↔ M.mem x B))
    (cB : M.mem C B) (kB : M.mem K B) (cK : M.mem C K) (wC : M.mem ω C) (wB : M.mem ω B)
    (bc : M.CardinalLessOrEqual I B ω) :
    ∃ X X' A N f g j l c₀ R₀ c₁ R₁,
      (∀ x, M.mem x X ↔ M.mem x B ∧ M.mem x C) ∧ (∀ x, M.mem x X' ↔ M.mem x Y ∧ M.mem x K) ∧
      M.TransitiveSet A ∧ M.TransitiveSet N ∧
      M.CardinalLessOrEqual I A ω ∧ Mc_iso_d X A f ∧ Mc_iso_d X' N g ∧
      M.MemberSubset f g ∧ Rd_entry_d C A g ∧ M.mem A N ∧ M.MemberSubset A N ∧
      Smem_d I c₀ A R₀ ∧ Smem_d I c₁ N R₁ ∧ Smap_d I ω c₀ a A C j ∧ Smap_d I ω c₁ b N K l ∧
      (∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y f) ∧ (∀ x y, Rd_entry_d y x l ↔ Rd_entry_d x y g) ∧
      Rd_entry_d ω ω j ∧ Rd_entry_d ω ω l ∧
      (∀ x, M.mem x X' → Fn0_d ω ω x → Rd_entry_d x x g) ∧
      (∀ s t, Rd_entry_d s t g → (∀ x, M.mem x s → Fn0_d ω ω x) →
        ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x N) ∧
      (∀ s t, Rd_entry_d s t f → (∀ x, M.mem x s → Fn0_d ω ω x) →
        ∀ x, M.mem x t ↔ M.mem x s ∧ M.mem x A) := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨X,x⟩ := KP.intersection_exists_d kp B C
  obtain ⟨Y₀,y⟩ := KP.intersection_exists_d kp Y K
  have cH := small.subset C cB
  have kH := small.subset K kB
  have cy := incl C cB
  have wK := trK C cK ω wC
  have sCX := (x ω).mpr ⟨wB,wC⟩
  have sKY := (y ω).mpr ⟨incl ω wB,wK⟩
  obtain_dep ⟨u,RX,subX,EX⟩ := Prep.selem_restrict_l Z hw outer trH low cH (trH C cH) small es cB x ⟨ω,sCX⟩
  obtain_dep ⟨v,RY,subY,EY⟩ := Prep.selem_restrict_l Z hw outer trH high kH (trH K kH) large el (incl K kB) y ⟨ω,sKY⟩
  obtain_dep ⟨A,f,j,c₀,R₀,trA,fiso,ji,ij,src₀,e₀⟩ := selem_collapse_l Z hw trC low subX EX
  obtain_dep ⟨N,g,l,c₁,R₁,trN,giso,_,il,src₁,e₁⟩ := selem_collapse_l Z hw trK high subY EY
  have sub : M.MemberSubset X Y₀ := fun t tx => (y t).mpr
    ⟨incl t ((x t).mp tx).1,trK C cK t ((x t).mp tx).2⟩
  have down t (tx : M.mem t X) a (at₀ : M.mem a t) (ay : M.mem a Y₀) : M.mem a X := by
    have aC := trC t ((x t).mp tx).2 a at₀
    exact (x a).mpr ⟨(trace a aC).mp ((y a).mp ay).1,aC⟩
  have same := mh_collapse_agree_l Z fiso.toMc_map_d giso.toMc_map_d trA trN down sub
  have graph : M.MemberSubset f g := by
    intro p pf
    obtain_dep ⟨s,_,t,_,st⟩ := fiso.function.1 p pf
    obtain_dep ⟨q,sq,qg⟩ := same s t ⟨p,st,pf⟩
    exact kpair_unique_l M Z.1 sq st ▸ qg
  have cY₀ := (y C).mpr ⟨cy,cK⟩
  obtain_dep ⟨D,dN,cd⟩ := giso.function.2.1 C cY₀
  have eq : D = A := Z.1.eq_of_same_members D A fun t => by
    constructor
    · intro td
      obtain_dep ⟨a,ag⟩ := giso.onto t (trN D dN t td)
      have ac := (giso.member a C t D ag cd).mpr td
      have aX := (x a).mpr ⟨(trace a ac).mp ((y a).mp (giso.function.bound_l ag).1).1,ac⟩
      obtain_dep ⟨b,bA,ab⟩ := fiso.function.2.1 a aX
      exact (fn0_function_l kp giso.function).1.2 a b t (same a b ab) ag ▸ bA
    · intro tA
      obtain_dep ⟨a,af⟩ := fiso.onto t tA
      exact (giso.member a C t D (same a t af) cd).mp ((x a).mp (fiso.function.bound_l af).1).2
  obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun a ha => ((x a).mp ha).1)
  obtain_dep ⟨h,hi⟩ := bc
  obtain_dep ⟨k,ki⟩ := ZF.exists_compositionInjection Z I ii hi
  have aω := ZF.exists_compositionInjection Z I ji.1 ki
  -- 先固定传递集 ω∪{ω}，再由逆初等图固定每个实际旧实数。
  have wX := selem_omega_subset_l I low.2 trC Z hw subX EX sCX
  obtain_dep ⟨E,ins⟩ := KP.exists_insert kp ω ω
  have trE : M.TransitiveSet E := fun a ha b hb => (ins b).mpr (.inl
    (((ins a).mp ha).elim (fun h => hw.transitive kp a h b hb) (fun eq => eq ▸ hb)))
  have subE : M.MemberSubset E X := fun a ha => ((ins a).mp ha).elim (wX a) (fun eq => eq.symm ▸ sCX)
  obtain_dep ⟨w,_,ow⟩ := fiso.function.2.1 ω sCX
  have eqw := mc_fixed_transitive_l (ZF.models_kpi_l Z) trE subE ((ins ω).mpr (.inr rfl))
    (fiso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trA ow)
  have wl := (il ω ω).mpr (same ω ω (eqw.symm ▸ ow))
  have wn := e₁.1.1.input_mem_of_pairMember wl
  have nat := e₁.natural_l Z hw trN trK src₁ high wn
  have real x (xy : M.mem x Y₀) (fx : Fn0_d ω ω x) : Rd_entry_d x x g := by
    obtain_dep ⟨t,tn,xt⟩ := giso.function.2.1 x xy
    have tx := (il x t).mpr xt
    have ft := (e₁.function_l Z hw trN trK src₁ high wl wl tx).mpr fx
    have fix := e₁.fixed_function_l Z hw trN trK src₁ high wl nat wn tn ft
      (fun _ n hn => nat n (ft.bound_l hn).2)
    exact e₁.1.1.1.2 t t x fix tx ▸ xt
  have law s t (st : Rd_entry_d s t g) (rs : ∀ x, M.mem x s → Fn0_d ω ω x) x :
      M.mem x t ↔ M.mem x s ∧ M.mem x N := by
    have tn := (giso.function.bound_l st).2
    have read {y} (yx : Rd_entry_d y x g) (ys : M.mem y s) : y = x :=
      (fn0_function_l kp giso.function).1.2 y y x (real y (giso.function.bound_l yx).1 (rs y ys)) yx
    constructor
    · intro xt
      have xn := trN t tn x xt
      obtain_dep ⟨y,yx⟩ := giso.onto x xn
      have ys := (giso.member y s x t yx st).mpr xt
      exact ⟨read yx ys ▸ ys,xn⟩
    · rintro ⟨xs,xn⟩
      obtain_dep ⟨y,yx⟩ := giso.onto x xn
      have fy := (e₁.function_l Z hw trN trK src₁ high wl wl ((il y x).mpr yx)).mp (rs x xs)
      have h := (fn0_function_l kp giso.function).1.2 y y x (real y (giso.function.bound_l yx).1 fy) yx
      exact (giso.member y s x t yx st).mp (h.symm ▸ xs)
  have law₀ s t (st : Rd_entry_d s t f) (rs : ∀ x, M.mem x s → Fn0_d ω ω x) x :
      M.mem x t ↔ M.mem x s ∧ M.mem x A := by
    have ta := (fiso.function.bound_l st).2
    have large := law s t (same s t st) rs x
    exact ⟨fun xt => ⟨(large.mp xt).1,trA t ta x xt⟩,fun ⟨xs,xa⟩ =>
      large.mpr ⟨xs,trN D dN x (eq.symm ▸ xa)⟩⟩
  exact_pack ⟨X,Y₀,A,N,f,g,j,l,c₀,R₀,c₁,R₁,x,y,trA,trN,aω,fiso,giso,graph,eq ▸ cd,eq ▸ dN,
    fun t ht => trN D dN t (eq.symm ▸ ht),src₀,src₁,e₀,e₁,ij,il,(ij ω ω).mpr (eqw.symm ▸ ow),wl,real,law,law₀⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_SynchronizedCollapse

section _merged_1_CollapsedProjection
/-! # 捕获全部树节点后的精确外部投影 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 把每个已捕获的分支沿实际坍塌逐项送入目标。反向沿逆初等图送回任意外部枝。
    两个方向都在背景中构造整张 ω 列的图，枝本身可以位于两个片段之外。 -/
theorem mh_collapsed_projection_l {ω X N g j K c R d S Q F T Q' F' T' : M.Domain}
    (hw : M.IsOmega ω) (trN : M.TransitiveSet N) (trK : M.TransitiveSet K)
    (src : Smem_d I c N R) (dst : Smem_d I d K S) (map : Smap_d I ω c d N K j)
    (iso : Mc_iso_d X N g) (inv : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y g)
    (wj : Rd_entry_d ω ω j) (qq : Rd_entry_d Q Q' g) (tt : Rd_entry_d T T' g)
    (space : Fseq_space_d I ω Q F) (space' : Fseq_space_d I ω Q' F') (tree : Tree_d F T)
    (capture : ∀ x, Tp_projection_d I ω ω Q F T x → ∃ q,
      M.IsSetFunctionFromTo I q ω Q ∧ M.IsLeftFunctionProjection I x q ω ω ∧
      ∀ n, M.mem n ω → ∃ s, M.mem s X ∧ M.mem s T ∧ M.IsRestrictionOf I s q n) :
    Tree_d F' T' ∧ ∀ x, Tp_projection_d I ω ω Q' F' T' x ↔ Tp_projection_d I ω ω Q F T x := by
  let kp := ZF.modelsKP Z
  let fn := fn0_function_l kp iso.function
  have qN := fn.output_mem_of_pairMember qq
  have tN := fn.output_mem_of_pairMember tt
  have qj := (inv Q Q').mpr qq
  have tj := (inv T T').mpr tt
  have nat := map.natural_l Z hw trN trK src dst (map.1.1.input_mem_of_pairMember wj)
  have node s' (hs' : M.mem s' T') : ∃ s n, M.mem n ω ∧ Rd_entry_d s' s j ∧
      M.mem s T ∧ M.IsSetFunctionFromTo I s n Q ∧ M.IsSetFunctionFromTo I s' n Q' := by
    obtain_dep ⟨s,_,ss⟩ := map.1.1.2.2 s' (trN T' tN s' hs')
    have hs := (map.member_l I Z hw src dst ss tj).mp hs'
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp (tree.1 s hs)
    exact_pack ⟨s,n,hn,ss,hs,fs,fn0_function_l kp ((map.function_l Z hw trN trK src dst (nat n hn) qj ss).mpr
      (fn0_of_function_l kp fs))⟩
  have tree' : Tree_d F' T' := by
    refine ⟨fun s' hs' => ?_,fun s' hs' t' ht' sub => ?_⟩
    · obtain_dep ⟨s,n,hn,_,_,_,fs'⟩ := node s' hs'
      exact (space' s').mpr ⟨n,hn,fs'⟩
    obtain_dep ⟨s,n,_,ss,hs,fs,fs'⟩ := node s' hs'
    obtain_dep ⟨m,hm,ft'⟩ := (space' t').mp ht'
    have mn : M.MemberSubset m n := fun i hi => by
      obtain_dep ⟨a,_,p,pr,pa⟩ := ft'.2.2 i hi
      exact fs'.input_mem_of_pairMember ⟨p,pr,sub p pa⟩
    obtain_dep ⟨t,rt⟩ := ZF.exists_restriction Z I s m
    have ft := rt.isSetFunctionFromTo fs mn
    have ts : M.MemberSubset t s := (ds_restrict_iff_l I ft fs.1).mp rt
    have ht := tree.2 s hs t ((space t).mpr ⟨m,hm,ft⟩) ts
    let φ : Formula 1 4 := .existsMem (.bound 3) (.conj (Formula.subset .newest (.bound 1))
      (fn0_m (.bound 2) (.bound 3) .newest))
    let ρ : Env M 4 := ⟨fun i => [s',m,Q',T'].get i,fun _ => ω⟩
    let η : Env M 4 := ⟨fun i => [s,m,Q,T].get i,fun _ => ω⟩
    have delta : φ.IsDelta0 := .existsMem _ (.conj (.atom _ _ _) (fn0_delta_l ..))
    have read (ξ : Env M 4) : Formula.satisfies ξ φ ↔ ∃ v, M.mem v (ξ.bound 3) ∧
        M.MemberSubset v (ξ.bound 0) ∧ Fn0_d (ξ.bound 1) (ξ.bound 2) v := by
      simp only [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,fn0_sat_l Z.1]
      rfl
    have p := smap_delta_l I Z hw trN trK src dst map φ
      (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) delta ρ η
      (Fin.cases ss (Fin.cases (nat m hm) (Fin.cases qj (Fin.cases tj (fun i => Fin.elim0 i)))))
    obtain_dep ⟨v,hv,vs,fv⟩ := (read ρ).mp (p.mpr ((read η).mpr ⟨t,ht,ts,fn0_of_function_l kp ft⟩))
    exact ((ds_restrict_iff_l I (fn0_function_l kp fv) fs'.1).mpr vs).eq Z.1
      ((ds_restrict_iff_l I ft' fs'.1).mpr sub) ▸ hv
  obtain_dep ⟨E,cut⟩ := KP.intersection_exists_d kp X Q
  obtain_dep ⟨k,restrict⟩ := ZF.exists_restriction Z I g E
  have kf : M.IsSetFunctionFromTo I k E Q' := fn0_function_l kp
    ((fn0_of_function_l kp (restrict.isSetFunctionFromTo fn (fun a h => ((cut a).mp h).1))).retarget_l
      (fun {a b} h => (iso.member a Q b Q' ((restrict.2 a b).mp h).2 qq).mp ((cut a).mp ((restrict.2 a b).mp h).1).2))
  refine ⟨tree',fun x => ⟨?_,?_⟩⟩
  · exact fun p => p.smap_l Z hw trN trK src dst map (map.1.1.input_mem_of_pairMember wj) qj tj space' space
  intro hp
  obtain_dep ⟨q,fq,proj,cap⟩ := capture x hp
  have lift n (hn : M.mem n ω) : ∃ s s', M.mem s' T' ∧ M.IsRestrictionOf I s q n ∧
      M.IsSetFunctionFromTo I s' n Q' ∧ ∀ i b, Rd_entry_d i b s' → ∃ a,
        Rd_entry_d i a s ∧ Rd_entry_d a b k := by
    obtain_dep ⟨s,sX,sT,sq⟩ := cap n hn
    obtain_dep ⟨s',_,ss⟩ := fn.2.2 s sX
    have sj := (inv s s').mpr ss
    have sub := hw.transitive kp n hn
    have fs := sq.isSetFunctionFromTo fq sub
    have fs' := fn0_function_l kp ((map.function_l Z hw trN trK src dst (nat n hn) qj sj).mpr
      (fn0_of_function_l kp fs))
    refine_pack ⟨s,s',(iso.member s T s' T' ss tt).mp sT,sq,fs',fun i b ib => ?_⟩
    obtain_dep ⟨a,ab⟩ := iso.onto b (trN Q' qN b (fs'.output_mem_of_pairMember ib))
    have ia := (map.entry_l Z hw trN trK src dst (nat i (sub i (fs'.input_mem_of_pairMember ib)))
      ((inv a b).mpr ab) sj).mp ib
    exact ⟨a,ia,(restrict.2 a b).mpr ⟨(cut a).mpr ⟨fn.input_mem_of_pairMember ab,fs.output_mem_of_pairMember ia⟩,ab⟩⟩
  have range {i a} (ia : Rd_entry_d i a q) : M.mem a E := by
    have hi := fq.input_mem_of_pairMember ia
    obtain_dep ⟨n,succ,hn⟩ := hw.1.2 i hi
    obtain_dep ⟨s,s',_,sq,fs',rows⟩ := lift n hn
    obtain_dep ⟨b,_,ib⟩ := fs'.2.2 i succ.predecessor_mem
    obtain_dep ⟨a₀,i₀,ab⟩ := rows i b ib
    exact fq.1.2 i a₀ a ((sq.2 i a₀).mp i₀).2 ia ▸ kf.input_mem_of_pairMember ab
  have fe := fn0_function_l kp ((fn0_of_function_l kp fq).retarget_l (fun _ _ h => range h))
  obtain_dep ⟨q',fq',graph⟩ := ZF.fseq_compose_l I Z kf fe
  refine ⟨q',fq',?_,proj.1,?_⟩
  · apply (tree_branch_l I Z hw space' fq').mpr
    intro n hn
    obtain_dep ⟨s,s',hs,sq,fs',rows⟩ := lift n hn
    refine ⟨s',hs,(ds_restrict_iff_l I fs' fq'.1).mpr ?_⟩
    intro p hp
    obtain_dep ⟨i,b,pr⟩ := fs'.1.1 p hp
    obtain_dep ⟨a,ia,ab⟩ := rows i b ⟨p,pr,hp⟩
    obtain_dep ⟨r,rr,rq⟩ := (graph.2 i b).mpr ⟨a,((sq.2 i a).mp ia).2,ab⟩
    exact kpair_unique_l M Z.1 rr pr ▸ rq
  · intro i a
    have put {a} (ia : Rd_entry_d i a x) : ∃ b z, Rd_entry_d i b q' ∧ KPair_d M b a z := by
      obtain_dep ⟨v,y,iv,pair⟩ := (proj.2 i a).mp ia
      obtain_dep ⟨b,_,vb⟩ := kf.2.2 v (range iv)
      have bj := (inv v b).mpr ((restrict.2 v b).mp vb).2
      obtain_dep ⟨a',z,_,_,ab,aj,_⟩ := map.kpair_preimage_l Z hw trN trK src dst bj pair
      have eq := fn.1.2 a a' a ((inv a a').mp aj) ((inv a a).mp (nat a (proj.1.output_mem_of_pairMember ia)))
      exact ⟨b,z,(graph.2 i b).mpr ⟨v,iv,vb⟩,eq ▸ ab⟩
    refine ⟨put,?_⟩
    rintro ⟨b,z,ib,pair⟩
    obtain_dep ⟨a',_,ia'⟩ := proj.1.2.2 i (fq'.input_mem_of_pairMember ib)
    obtain_dep ⟨b',z',ib',pair'⟩ := put ia'
    have eq := fq'.1.2 i b' b ib' ib
    exact (kpair_injective_l M (eq ▸ pair') pair).1 ▸ ia'

end YesMetaZFC.SetTheory.Pmax
end _merged_1_CollapsedProjection
