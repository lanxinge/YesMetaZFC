import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalWitness
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedCritical

/-! # 将整张坏枝下降表转置成实际结点函数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_vector_read_d / it_vector_read_m (F i b a) in M using Z.1 :=
  ⟪∃ f, rd_entry0_sat_l(b,f,F) ∧ rd_entry0_sat_l(i,a,f)⟫

private set_predicate It_vector_row_d / it_vector_row_m (B θ F i u) in M using Z.1 :=
  ⟪∃ D f, kpair0_sat_l(u,D,f) ∧ Fn0_d(D,θ,f) ∧
    (∀ b, b ∈ D ↔ b ∈ B ∧ i ∈ b) ∧
    (∀ b a, rd_entry0_sat_l(b,a,f) ↔ b ∈ D ∧ It_vector_read_d(F,i,b,a))⟫

/-- 同一实际函数给出全部结点的坏枝定义域和下降序数图。 -/
structure It_desc_vectors_d (ω T Q G B θ H C : M.Domain) : Prop where
  bad : ∀ b, M.mem b B ↔ It_branch_d ω T b ∧ ¬ It_wf_branch_d Z ω ω T Q G b
  ordinal : M.IsOrdinal θ
  function : Fn0_d ω C H
  rows : ∀ i u, Rd_entry_d i u H → ∃ D f, KPair_d M u D f ∧ Fn0_d D θ f ∧
      (∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b) ∧
      ∀ b a, Rd_entry_d b a f → M.IsOrdinal a ∧ Ep_at_d Q i a
  drops : ∀ i j u v D E f h b a x g, M.mem i j → It_map_d G i j g →
      Rd_entry_d i u H → Rd_entry_d j v H → KPair_d M u D f → KPair_d M v E h →
      Rd_entry_d b a f → Rd_entry_d b x h → ∃ y, Rd_entry_d a y g ∧ M.mem x y

/-- 同一个坏枝表在每个背景结点给出确切的定义域和原序数值。
    所有边的下降都使用同一条坏枝的同一张原下降图。 -/
theorem It_desc_table_d.vectors_l (CM : M.Models ZFC)
    {ω T Q G : M.Domain} (d : It_desc_table_d Z ω T Q G) :
    ∃ B θ H C, It_desc_vectors_d Z ω T Q G B θ H C := by
  obtain_dep ⟨B,C,F,θ,bs,ff,ord,law⟩ := d
  have vector (i : M.Domain) :
      ∃ D f, Fn0_d D θ f ∧ (∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b) ∧
        ∀ b a, Rd_entry_d b a f ↔ M.mem b D ∧ It_vector_read_d F i b a := by
    let ρ : Env M 1 := ⟨fun _ => i,fun _ => i⟩
    let φ : UnarySchema 1 := { code := .mem 1 0 }
    obtain_dep ⟨D,dom⟩ := ZF.separation_exists_d Z φ ρ B
    let η : Env M 2 := ⟨Fin.cases i (fun _ => F),fun _ => i⟩
    let ψ : BinarySchema 2 := { code := closedₛ it_vector_read_m (.bound 3) (.bound 2) (.bound 1) .newest }
    have sat b a : ψ.denote η b a ↔ It_vector_read_d F i b a :=
      readₛ it_vector_read_sat_l Z ((η.push b).push a) ..
    obtain_dep ⟨f,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := D) (target := θ)
      (fun b db => by
        obtain_dep ⟨bB,ib⟩ := (dom b).mp db
        obtain_dep ⟨h,_,bh⟩ := ff.2.2 b bB
        obtain_dep ⟨A,fh⟩ := (law b h bh).1.1
        obtain_dep ⟨a,_,ia⟩ := fh.2.1 i ib
        exact ⟨a,(sat b a).mpr ⟨h,bh,ia⟩⟩)
      (fun b _ a c ha hc => by
        obtain_dep ⟨f,bf,ia⟩ := (sat b a).mp ha
        obtain_dep ⟨h,bh,ic⟩ := (sat b c).mp hc
        have eq := ff.1.2 b f h bf bh
        subst h
        obtain_dep ⟨_,fn⟩ := (law b f bf).1.1
        exact (fn0_function_l (ZF.modelsKP Z) fn).1.2 i a c ia ic)
      (fun b a _ ha => by
        obtain_dep ⟨f,bf,ia⟩ := (sat b a).mp ha
        exact (law b f bf).2 i a ia)
    exact ⟨D,f,fn0_of_function_l (ZF.modelsKP Z) fn,dom,
      fun b a => (read b a).trans (and_congr_right fun _ => sat b a)⟩
  have bounds {i D f} (read : ∀ b a, Rd_entry_d b a f ↔ M.mem b D ∧ It_vector_read_d F i b a)
      {b a} (ba : Rd_entry_d b a f) : M.IsOrdinal a ∧ Ep_at_d Q i a := by
    obtain_dep ⟨_,h,bh,ia⟩ := (read b a).mp ba
    exact (law b h bh).1.2.1 i a ia
  let ξ : Env M 3 := ⟨fun i => [F,θ,B].get i,fun _ => F⟩
  let χ : BinarySchema 3 := { code := closedₛ it_vector_row_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have reads i u : χ.denote ξ i u ↔ It_vector_row_d B θ F i u :=
    readₛ it_vector_row_sat_l Z Z ((ξ.push i).push u) ..
  obtain_dep ⟨C,H,hH,rows⟩ := ZFC.collect_choice_l I CM χ ξ ω (by
    intro i _
    obtain_dep ⟨D,f,fn,dom,read⟩ := vector i
    obtain_dep ⟨u,ud⟩ := (I).total D f
    exact ⟨u,(reads i u).mpr ⟨D,f,ud,fn,dom,read⟩⟩)
  refine ⟨B,θ,H,C,⟨bs,ord,fn0_of_function_l (ZF.modelsKP Z) hH,?_,?_⟩⟩
  · intro i u iu
    obtain_dep ⟨D,f,p,fn,dom,read⟩ := (reads i u).mp (rows i u iu)
    exact_pack ⟨D,f,p,fn,dom,fun _ _ ba => bounds read ba⟩
  intro i j u v D E f h b a x g ij hg iu jv pu pv ba bx
  obtain_dep ⟨D',f',pu',_,_,r₀⟩ := (reads i u).mp (rows i u iu)
  obtain_dep ⟨E',h',pv',_,_,r₁⟩ := (reads j v).mp (rows j v jv)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu pu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  obtain_dep ⟨_,w,bw,ia⟩ := (r₀ b a).mp ba
  obtain_dep ⟨_,w',bw',jx⟩ := (r₁ b x).mp bx
  have eq := ff.1.2 b w w' bw bw'
  exact (law b w bw).1.2.2 i j g a x ij hg ia (eq.symm ▸ jx)

/-- 一个结点的枝函数真的属于该背景模型。只使用原坏枝的大小及值的实际归属。 -/
theorem it_bad_vector_mem_l (CM : M.Models ZFC)
    {ω τ κ K X R B P i D θ f : M.Domain}
    (source : Ep_source_d I ω κ K X R) (closed : Ec_closed_d τ X)
    (pow : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (branches : ∀ b, M.mem b B → M.MemberSubset b ω)
    (fn : Fn0_d D θ f) (domain : ∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b)
    (values : ∀ b a, Rd_entry_d b a f → M.mem a X) : M.mem f X := by
  obtain_dep ⟨c,m⟩ := source.code
  have tr := source.transitive
  have subset : M.MemberSubset D P := fun b hb => (pow b).mpr (branches b ((domain b).mp hb).1)
  obtain_dep ⟨e,ei⟩ := ZF.exists_inclusionInjection Z I subset
  obtain_dep ⟨g,gi⟩ := size
  have keys b (hb : M.mem b D) : M.mem b X :=
    closed.real_l Z source m pow ⟨g,gi⟩ (branches b ((domain b).mp hb).1)
  exact closed.small_graph_l Z CM source.omega source.omega_mem tr m source.theory
    (source.algebra_l (ZF.modelsKP Z)).pair (ZF.exists_compositionInjection Z I ei gi) fn keys values

/-- 用复制图中指定结点的真实源读取同一张表。 -/
theorem It_desc_vectors_d.capture_l (CM : M.Models ZFC)
    {ω τ T Q G B θ H C P i c κ K X R u : M.Domain}
    (d : It_desc_vectors_d Z ω T Q G B θ H C) (diagram : It_diagram_d I ω ω T Q G)
    (hc : Rd_entry_d i c Q) (model : Smem_d I c X R)
    (source : Ep_source_d I ω κ K X R) (closed : Ec_closed_d τ X)
    (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (iu : Rd_entry_d i u H) :
    ∃ D f, KPair_d M u D f ∧ Fn0_d D θ f ∧ (∀ b, M.mem b D ↔ M.mem b B ∧ M.mem i b) ∧ M.mem f X := by
  obtain_dep ⟨D,f,p,ff,dom,vals⟩ := d.rows i u iu
  refine_pack ⟨D,f,p,ff,dom,it_bad_vector_mem_l Z CM source closed power size
    (fun b hb => ((d.bad b).mp hb).1.subset) ff dom ?_⟩
  intro b a ba
  obtain_dep ⟨e,Y,S,ie,k,ha⟩ := (vals b a ba).2
  have eq := diagram.model_function.2 i e c ie hc
  subst e
  exact (kpair_injective_l M k model.1.1).1 ▸ ha

/-- 沿任意严格树边，原函数的像仍使用字面相同的坏枝指标。
    后继函数在它的整个定义域上逐点小于前驱函数的像。 -/
theorem It_desc_vectors_d.transport_l
    {ω τ T Q G B θ H C P i j g c d κ K X R Y S u v D E f h : M.Domain}
    (vectors : It_desc_vectors_d Z ω T Q G B θ H C) (diagram : It_diagram_d I ω ω T Q G)
    (ig : Rd_entry_d i c Q) (jg : Rd_entry_d j d Q) (mx : Smem_d I c X R) (my : Smem_d I d Y S)
    (hy : M.TransitiveSet Y) (source : Ep_source_d I ω κ K X R)
    (closed : Ec_closed_d τ X) (power : M.IsPowerSetOf P ω) (size : M.CardinalLessOrEqual I P τ)
    (ij : M.mem i j) (hg : It_map_d G i j g)
    (iu : Rd_entry_d i u H) (jv : Rd_entry_d j v H) (pu : KPair_d M u D f) (pv : KPair_d M v E h)
    (fX : M.mem f X) :
    Rd_entry_d D D g ∧ M.MemberSubset E D ∧
    ∃ f' C', M.mem f' Y ∧ M.mem C' Y ∧ Rd_entry_d f f' g ∧ Fn0_d D C' f' ∧
      ∀ b a, Rd_entry_d b a h → ∃ x, Rd_entry_d b x f' ∧ M.mem a x := by
  obtain_dep ⟨D',f₀,pu',ff,dom,_⟩ := vectors.rows i u iu
  obtain_dep ⟨E',h₀,pv',fh,dom',_⟩ := vectors.rows j v jv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pu pu'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pv pv'
  have hω := source.omega
  have hx := source.transitive
  have map := diagram.elementary i j g c X R d Y S hg ig jg mx.1 my.1
  have DX := sc_function_domain_mem_l Z hω hx mx source.theory fX ff
  have subs b (bD : M.mem b D) := ((vectors.bad b).mp ((dom b).mp bD).1).1.subset
  have jD := ec_real_family_fixed_l Z source closed mx my hy map power size DX subs
  have sub : M.MemberSubset E D := fun b hb => by
    obtain_dep ⟨bB,jb⟩ := (dom' b).mp hb
    exact (dom b).mpr ⟨bB,((vectors.bad b).mp bB).1.down i j (diagram.map_bound_l Z hg) jb⟩
  obtain_dep ⟨C₀,cX,range⟩ := sc_range_source_l Z hω hx mx source.theory fX
  obtain_dep ⟨C',cY,im⟩ := map.1.1.2.2 C₀ cX
  obtain_dep ⟨f',fY,jf⟩ := map.1.1.2.2 f fX
  have fC := ff.retarget_l (fun {b a} ba => (range a).mpr ⟨b,ba⟩)
  refine_pack ⟨jD,sub,f',C',fY,cY,jf,(map.function_l Z hω hx hy mx my jD im jf).mp fC,?_⟩
  intro b a ba
  have bD := sub b (fh.bound_l ba).1
  obtain_dep ⟨x,_,bx⟩ := ff.2.1 b bD
  obtain_dep ⟨y,xy,ay⟩ := vectors.drops i j u v D E f h b x a g ij hg iu jv pu pv bx ba
  have jb := ec_subset_omega_fixed_l Z hω hx hy mx my map source.omega_mem (hx D DX b bD) (subs b bD)
  exact ⟨y,(map.entry_l Z hω hx hy mx my jb xy jf).mp bx,ay⟩

end YesMetaZFC.SetTheory.LargeCardinal
