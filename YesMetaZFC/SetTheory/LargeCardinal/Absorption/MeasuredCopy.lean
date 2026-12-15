import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRoot
import YesMetaZFC.Model.SetTheory.ReducedPower.Copy
import YesMetaZFC.Model.SetTheory.Relations.Collapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLow
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Transfer

/-! # 正规测度的内部代表复制 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 相对超滤只读取给定子集代数里的集合，在传递载体中逐项绝对。 -/
private theoremₛ nm_relative_abs_l {X} (tr : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X}) (D P U : (rt_model_l X nx).Domain) :
    FilterZF.Rel_ultra_d D P U ↔ FilterZF.Rel_ultra_d D.val P.val U.val := by
  let N := rt_model_l X nx
  have sub (a b : N.Domain) : N.MemberSubset a b ↔ M.MemberSubset a.val b.val :=
    ⟨fun h x hx => h ⟨x,tr a.val a.property x hx⟩ hx,fun h x hx => h x.val hx⟩
  have diff (a b c : N.Domain) :
      (∀ x : N.Domain, N.mem x c ↔ N.mem x a ∧ ¬ N.mem x b) ↔
      (∀ x : M.Domain, M.mem x c.val ↔ M.mem x a.val ∧ ¬ M.mem x b.val) :=
    ⟨fun h x => ⟨fun hx => (h ⟨x,tr c.val c.property x hx⟩).mp hx,
      fun hx => (h ⟨x,tr a.val a.property x hx.1⟩).mpr hx⟩,fun h x => h x.val⟩
  have inter (a b c : N.Domain) :
      (∀ x : N.Domain, N.mem x c ↔ N.mem x a ∧ N.mem x b) ↔
      (∀ x : M.Domain, M.mem x c.val ↔ M.mem x a.val ∧ M.mem x b.val) :=
    ⟨fun h x => ⟨fun hx => (h ⟨x,tr c.val c.property x hx⟩).mp hx,
      fun hx => (h ⟨x,tr a.val a.property x hx.1⟩).mpr hx⟩,fun h x => h x.val⟩
  constructor
  · intro h
    refine_pack ⟨⟨fun a ha => (sub ⟨a,tr P.val P.property a ha⟩ D).mp (h.field.bounds _ ha),
      h.field.top,fun a ha => ?_,fun a b ha hb => ?_⟩,
      ⟨fun a ha => (sub ⟨a,tr U.val U.property a ha⟩ D).mp (h.base.bounds _ ha),
      h.base.top,fun a b ha hb => ?_⟩,(sub U P).mp h.admissible,
      fun a b ha hb ab => h.upward ⟨a,tr U.val U.property a ha⟩ ⟨b,tr P.val P.property b hb⟩ ha hb ((sub _ _).mpr ab),
      fun a ha => ?_,
      fun a b ha hb eq => h.decides ⟨a,tr P.val P.property a ha⟩ ⟨b,tr P.val P.property b hb⟩ ha hb ((diff D _ _).mpr eq)⟩
    · obtain_dep ⟨b,hb,eq⟩ := h.field.diff ⟨a,tr P.val P.property a ha⟩ ha
      exact ⟨b.val,hb,(diff D _ b).mp eq⟩
    · obtain_dep ⟨c,hc,eq⟩ := h.field.inter ⟨a,tr P.val P.property a ha⟩ ⟨b,tr P.val P.property b hb⟩ ha hb
      exact ⟨c.val,hc,(inter _ _ c).mp eq⟩
    · obtain_dep ⟨c,hc,ca,cb⟩ := h.base.meet ⟨a,tr U.val U.property a ha⟩ ⟨b,tr U.val U.property b hb⟩ ha hb
      exact ⟨c.val,hc,(sub c _).mp ca,(sub c _).mp cb⟩
    · obtain_dep ⟨x,hx⟩ := h.proper ⟨a,tr U.val U.property a ha⟩ ha
      exact ⟨x.val,hx⟩
  · intro h
    refine_pack ⟨⟨fun a ha => (sub a D).mpr (h.field.bounds a.val ha),h.field.top,fun a ha => ?_,fun a b ha hb => ?_⟩,
      ⟨fun a ha => (sub a D).mpr (h.base.bounds a.val ha),h.base.top,fun a b ha hb => ?_⟩,
      (sub U P).mpr h.admissible,fun a b ha hb ab => h.upward a.val b.val ha hb ((sub a b).mp ab),
      fun a ha => ?_,fun a b ha hb eq => h.decides a.val b.val ha hb ((diff D a b).mp eq)⟩
    · obtain_dep ⟨b,hb,eq⟩ := h.field.diff a.val ha
      exact ⟨⟨b,tr P.val P.property b hb⟩,hb,(diff D a _).mpr eq⟩
    · obtain_dep ⟨c,hc,eq⟩ := h.field.inter a.val b.val ha hb
      exact ⟨⟨c,tr P.val P.property c hc⟩,hc,(inter a b _).mpr eq⟩
    · obtain_dep ⟨c,hc,ca,cb⟩ := h.base.meet a.val b.val ha hb
      exact ⟨⟨c,tr U.val U.property c hc⟩,hc,(sub _ a).mpr ca,(sub _ b).mpr cb⟩
    · obtain_dep ⟨x,hx⟩ := h.proper a.val ha
      exact ⟨⟨x,tr a.val a.property x hx⟩,hx⟩

private set_predicate Nm_above_d / nm_above_m (x v) in M :=
  ⟪x ∈ v⟫

private theoremₛ nm_above_delta_l {n} (x v : Term n) : (nm_above_m x v).IsDelta0 := .mem ..

private set_predicate Nm_tail_slice_d / nm_tail_slice_m (A k x v) in M :=
  ⟪v ∈ A ↔ v ∈ k ∧ x ∈ v⟫

private theoremₛ nm_tail_slice_delta_l {n} (A k x v : Term n) : (nm_tail_slice_m A k x v).IsDelta0 :=
  .iff (.mem ..) (.conj (.mem ..) (.mem ..))

private set_predicate Nm_large_fiber_d / nm_large_fiber_m (f u x) in M :=
  ⟪∃ y ∈ x, ∃ B ∈ u, ∀ v ∈ B, rd_entry0_sat_l(v, y, f)⟫

private theoremₛ nm_large_fiber_delta_l {n} (f u x : Term n) : (nm_large_fiber_m f u x).IsDelta0 :=
  .existsMem _ (.existsMem _ (.forallMem _ (rd_entry0_delta_l ..)))

private set_predicate Nm_fix_d / nm_fix_m (π V i x) in M :=
  ⟪∀ x', rd_entry0_sat_l(x, x', π) → x' ∈ V → rd_entry0_sat_l(x, x, i)⟫

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theoremₛ nm_uniform_l {ω c X R k} (hw : M.IsOmega ω)
    (xt : M.TransitiveSet X) (mx : Smem_d I c X R) (th : Sc_theory_d I ω X R)
    (coll : Sc_collection_d I ω X R) (kx : M.mem k X) (hk : M.IsOrdinal k) :
    Sc_uniform_d I ω X R k := by
  obtain_dep ⟨f,hf,ff,graph⟩ := sc_identity_l Z hw xt mx th kx
  exact (sc_collection_mem_l I (ZF.modelsKP Z) xt mx).mp coll k kx
    ⟨k,f,kx,hf,⟨hk,fun x hx => ⟨x,hx,(graph x x).mpr ⟨hx,rfl⟩⟩,
      fun _ hx _ hb _ hc => ff.2.2 _ hx _ hb _ hc,
      fun x _ y _ z _ xz yz => ((graph x z).mp xz).2.trans ((graph y z).mp yz).2.symm⟩⟩

private theoremₛ nm_ext_l {c X R} (xt : M.TransitiveSet X) (mx : Smem_d I c X R) :
    Wc_ext_d X R := by
  intro x hx y hy eq
  exact Z.1.eq_of_same_members x y fun z =>
    ⟨fun h => ((mx.2 z y).mp ((eq z (xt x hx z h)).mp ((mx.2 z x).mpr ⟨xt x hx z h,hx,h⟩))).2.2,
     fun h => ((mx.2 z x).mp ((eq z (xt y hy z h)).mpr ((mx.2 z y).mpr ⟨xt y hy z h,hy,h⟩))).2.2⟩

private theoremₛ nm_make_model_l {ω c X R k u} (hw : M.IsOmega ω)
    (xt : M.TransitiveSet X) (mx : Smem_d I c X R) (th : Sc_theory_d I ω X R)
    (kx : M.mem k X) (u₀ : FilterZF.Base_d k u) :
    ∃ G o g C T, (∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d k X f) ∧ Rp_model_d I k X u R o G g C T := by
  obtain_dep ⟨G,gs⟩ := rp_family_exists_l (ZF.modelsKP Z) k X X
  obtain_dep ⟨f,hf,ff,_⟩ := sc_identity_l Z hw xt mx th kx
  obtain_dep ⟨o,g,C,T,model⟩ := rp_model_exists_l I Z u₀ (fun f hf => ((gs f).mp hf).2)
    ⟨f,(gs f).mpr ⟨hf,ff.mono_target_l (xt k kx)⟩⟩ R
  exact_pack ⟨G,o,g,C,T,gs,model⟩

/-- 源只使用其内部幂集。返回图把这个幂集和测度对应到包含全部子集的目标层。 -/
private theoremₛ nm_relative_return_l {ω c d X R Y S π k κ u U}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d I c X R) (my : Smem_d I d Y S) (j : Smap_d I ω c d X Y π)
    (kk : Rd_entry_d k κ π) (uu : Rd_entry_d u U π) (power : Sc_power_d X)
    (subsets : ∀ A, M.MemberSubset A κ → M.mem A Y) (hU : Nm_measure_d κ U) :
    ∃ P Q, FilterZF.Source_d X k P ∧ FilterZF.Source_d Y κ Q ∧
      FilterZF.Rel_ultra_d k P u ∧ FilterZF.Rel_ultra_d κ Q U := by
  have kX := j.1.1.input_mem_of_pairMember kk
  have κY := j.1.1.output_mem_of_pairMember kk
  have uX := j.1.1.input_mem_of_pairMember uu
  have UY := j.1.1.output_mem_of_pairMember uu
  obtain_dep ⟨P,pX,hP⟩ := power k kX
  obtain_dep ⟨Q,qY,pq⟩ := j.1.1.2.2 P pX
  have hQ := j.power_l Z hw xt yt mx my kk pq hP
  have Qall : M.IsPowerSetOf Q κ := fun A => (hQ A).trans ⟨And.right,fun h => ⟨subsets A h,h⟩⟩
  have v := FilterZF.maximal_relative_l (ZF.modelsKP Z) hU.ultra Qall
  let nx : Nonempty {x // M.mem x X} := ⟨⟨k,kX⟩⟩
  let ny : Nonempty {y // M.mem y Y} := ⟨⟨κ,κY⟩⟩
  have v₀ : FilterZF.Rel_ultra_d (ℳ := rt_model_l Y ny) ⟨κ,κY⟩ ⟨Q,qY⟩ ⟨U,UY⟩ :=
    (nm_relative_abs_l yt ny ⟨κ,κY⟩ ⟨Q,qY⟩ ⟨U,UY⟩).mpr v
  have u₀ : FilterZF.Rel_ultra_d (ℳ := rt_model_l X nx) ⟨k,kX⟩ ⟨P,pX⟩ ⟨u,uX⟩ := by
    transferₛ from v₀ via [smem_formula_l I my ny, j, smem_formula_l I mx nx]
      using [uu, pq, kk] reading FilterZF.rel_ultra_sat_l
  exact_pack ⟨P,Q,hP,hQ,(nm_relative_abs_l xt nx ⟨k,kX⟩ ⟨P,pX⟩ ⟨u,uX⟩).mp u₀,v⟩


/-- 沿返回图复制两边各自拥有的正规超幂代表。目标商的良基性来自原测度的
可数完备性，源商的良基性则沿实际复制图回拉。两个常值嵌入与返回图交换，
源的临界点严格上升且其下的秩段逐点固定。 -/
theoremₛ nm_copy_step_l ..
    (hw) (wκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (xt yt mx my j kk uu)
    (theory : Sc_theory_d I ω X R) (collect : Sc_collection_d I ω X R) (power subsets) (measure : Nm_measure_d κ U) :
    ∃ a X₁ R₁ b Y₁ S₁ i j₁ π₁,
      ∃ mx₁ : Smem_d I a X₁ R₁, M.TransitiveSet X₁ ∧ Smem_d I b Y₁ S₁ ∧ M.TransitiveSet Y₁ ∧
      Smap_d I ω c a X X₁ i ∧ Smap_d I ω d b Y Y₁ j₁ ∧ Smap_d I ω a b X₁ Y₁ π₁ ∧
      (∀ x y x₁ y₁, Rd_entry_d x y π → Rd_entry_d x x₁ i → Rd_entry_d y y₁ j₁ → Rd_entry_d x₁ y₁ π₁) ∧
      (∃ k₁ u₁ : (smdl_structure_l I (R := R₁) mx₁.1.2.1).Domain,
        Rd_entry_d k k₁.val i ∧ Rd_entry_d u u₁.val i ∧ M.mem k k₁.val ∧ Nm_measure_d k₁ u₁) ∧
      (∀ V, V_d I κ V → ∀ x x', Rd_entry_d x x' π → M.mem x' V → Rd_entry_d x x i) ∧
      ∃ H t p C T F l, (∀ f, M.mem f H ↔ M.mem f Y ∧ Fn0_d κ Y f) ∧
        Rp_model_d I κ Y U S t H p C T ∧ Wc_graph_d C T F ∧ M.IsSetBijectionFromTo I F C Y₁ ∧
        (∀ x B, Rd_entry_d x B l ↔ M.mem x Y ∧ ∃ f, M.mem f H ∧ Rs_const_d κ x f ∧ Rd_entry_d f B p) ∧
        ∀ x y, Rd_entry_d x y j₁ ↔ M.mem x Y ∧ ∃ B, Rd_entry_d x B l ∧ Rd_entry_d B y F := by
  have kp := ZF.modelsKP Z
  have kX := j.1.1.input_mem_of_pairMember kk
  have κY := j.1.1.output_mem_of_pairMember kk

  have hk : M.IsOrdinal k := by transferₛ from hκ via j
  haveₛ ty := theory.map_l .. Z hw mx.1 my.1 j
        cy := Sc_collection_d.map_l .. Z hw collect mx.1 my.1 (smem_ext_l I mx.1 mx.2 xt Z.1)
          (smem_ext_l I my.1 my.2 yt Z.1) j
        sx := nm_uniform_l .. hZFC hw xt mx theory collect kX hk
        sy := nm_uniform_l .. hZFC hw yt my ty cy κY hκ
  obtain_dep ⟨P,Q,p,q,uf,vf⟩ := nm_relative_return_l hZFC hw xt yt mx my j kk uu power subsets measure
  obtain_dep ⟨G,o,p₀,C₀,T₀,g,m₀⟩ := nm_make_model_l hZFC hw xt mx theory kX uf.base
  obtain_dep ⟨H,t,p₁,C₁,T₁,h,m₁⟩ := nm_make_model_l hZFC hw yt my ty κY vf.base
  obtain_dep ⟨i₀,ei₀,ci₀⟩ := rs_constant_embedding_l Z hw xt mx theory sx kX p uf g m₀
  obtain_dep ⟨i₁,ei₁,ci₁⟩ := rs_constant_embedding_l Z hw yt my ty sy κY q vf h m₁
  obtain_dep ⟨K,e,hK,ke,ee,lift⟩ := rs_copy_embedding_l Z hw xt yt mx my j theory sx sy kk p q uf vf
    (fun _ _ _ aa => j.member_l I Z hw mx my aa uu) g h m₀ m₁
  obtain_dep ⟨S₀,wY,rY⟩ := wf_membership_l Z Y
  have wy : Wf_rel_d Y S := fun A sub ha => (wY A sub ha).imp fun a amin =>
    ⟨amin.1,fun z hz zr => amin.2 z hz ((rY z a).mpr ((my.2 z a).mp zr))⟩
  haveₛ w₁ := rp_wf_l .. Z hw (ZFC.dc_l I hZFC hw) measure.ultra.1
          (ed_countable_l wκ measure.ultra.2.1 measure.complete) (fun _ h => h) wy m₁
        w₀ := wf_of_map_l .. Z w₁ (fn0_of_function_l kp ee.1.1)
          (fun x y a b xy xa yb => (ee.relation_l I Z hw m₀.code m₁.code xa yb).mp xy)
  obtain_dep ⟨X₁,F₀,B₀,a,R₁,tx,wc₀,_,ex,ef₀,_,inv₀,eb₀⟩ := wc_smaps_l Z hw m₀.code w₀
    (ei₀.extensional_l Z hw mx.1 m₀.code (nm_ext_l hZFC xt mx))
  obtain_dep ⟨Y₁,F₁,B₁,b,S₁,ty₁,wc₁,bj₁,ey,ef₁,_,_,_⟩ := wc_smaps_l Z hw m₁.code w₁
    (ei₁.extensional_l Z hw my.1 m₁.code (nm_ext_l hZFC yt my))
  obtain_dep ⟨i,hi,si⟩ := smap_comp_l I Z ei₀ ef₀
  obtain_dep ⟨j₁,hj₁,sj₁⟩ := smap_comp_l I Z ei₁ ef₁
  obtain_dep ⟨q₁,hq₁,sq₁⟩ := smap_comp_l I Z ee ef₁
  obtain_dep ⟨π₁,hπ₁,sπ₁⟩ := smap_comp_l I Z eb₀ hq₁
  have constant {x y f g} (xy : Rd_entry_d x y π) (fg : Rd_entry_d f g π)
      (h : Rs_const_d k x f) : Rs_const_d κ y g :=
    rs_constant_image_l Z hw xt yt mx my j kk xy fg h
  refine_pack ⟨a,X₁,R₁,b,Y₁,S₁,i,j₁,π₁,ex,tx,ey,ty₁,hi,hj₁,hπ₁,?_,?_,?_,
    H,t,p₁,C₁,T₁,F₁,i₁,h,m₁,wc₁,bj₁,ci₁,sj₁⟩
  · intro x y x₁ y₁ xy xx yy
    obtain_dep ⟨_,B,xB,Bx⟩ := (si x x₁).mp xx
    obtain_dep ⟨_,f,hf,fc,fB⟩ := (ci₀ x B).mp xB
    obtain_dep ⟨f',_,ff⟩ := j.1.1.2.2 f ((g f).mp hf).1
    have kf := (ke f f').mpr ⟨hf,ff⟩
    obtain_dep ⟨D,_,fD⟩ := m₁.map.projection.2.2 f' (hK.output_mem_of_pairMember kf)
    have yD := (ci₁ y D).mpr ⟨j.1.1.output_mem_of_pairMember xy,f',
      hK.output_mem_of_pairMember kf,constant xy ff fc,fD⟩
    obtain_dep ⟨_,E,yE,Ey⟩ := (sj₁ y y₁).mp yy
    have eD := ei₁.1.1.1.2 y D E yD yE
    exact (sπ₁ x₁ y₁).mpr ⟨hi.1.1.output_mem_of_pairMember xx,B,
      (inv₀ B x₁).mpr Bx,
      (sq₁ B y₁).mpr ⟨ei₀.1.1.output_mem_of_pairMember xB,D,by balance [lift] ,eD.symm ▸ Ey⟩⟩
  · have tail x (xk : M.mem x k) : ∃ A, M.mem A u ∧ ∀ v, M.mem v A ↔ M.mem v k ∧ M.mem x v := by
      let ψ : UnarySchema 1 := { code := closedₛ nm_above_m (.bound 1) .newest }
      let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
      obtain_dep ⟨A,aX,as⟩ := sc_separate_source_l I Z hw xt mx theory ψ
        (deltaₛ nm_above_delta_l ..) ρ (fun _ => xt k kX x xk) kX
      have spec v : M.mem v A ↔ M.mem v k ∧ M.mem x v :=
        (as v).trans (and_congr_right fun _ => readₛ nm_above_sat_l ..)
      obtain_dep ⟨x',_,xx'⟩ := j.1.1.2.2 x (xt k kX x xk)
      obtain_dep ⟨A',_,aa⟩ := j.1.1.2.2 A aX
      let ρ₀ : Env M 3 := ⟨Fin.cases A (Fin.cases k (fun _ => x)),fun _ => x⟩
      let ρ₁ : Env M 3 := ⟨Fin.cases A' (Fin.cases κ (fun _ => x')),fun _ => x'⟩
      have moved := j.forall_delta_l Z hw xt yt mx my (nm_tail_slice_m (.bound 1) (.bound 2) (.bound 3) .newest)
        (nm_tail_slice_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (nm_tail_slice_delta_l ..)
        ρ₀ ρ₁ (Fin.cases aa (Fin.cases kk (fun _ => xx')))
      have out : ∀ v, M.mem v Y → (M.mem v A' ↔ M.mem v κ ∧ M.mem x' v) := fun v hv =>
        (nm_tail_slice_sat_l _ _ _ _ _).mp (moved.mp (fun w _ => (nm_tail_slice_sat_l _ _ _ _ _).mpr (spec w)) v hv)
      have xκ := (j.member_l I Z hw mx my xx' kk).mp xk
      obtain_dep ⟨B,hB,Bs⟩ := nu_tail_l Z hκ measure.ultra measure.nonprincipal measure.complete xκ
      have eq : A' = B := Z.1.eq_of_same_members _ _ (fun v => ⟨fun hv =>
        (Bs v).mpr ((out v (yt A' (j.1.1.output_mem_of_pairMember aa) v hv)).mp hv),
        fun hv => (out v (yt κ κY v ((Bs v).mp hv).1)).mpr ((Bs v).mp hv)⟩)
      exact ⟨A,(j.member_l I Z hw mx my aa uu).mpr (eq.symm ▸ hB),spec⟩
    obtain_dep ⟨f,hf,ff,fs⟩ := sc_identity_l Z hw xt mx theory kX
    obtain_dep ⟨B,hB,fB⟩ := m₀.map.projection.2.2 f ((g f).mpr ⟨hf,ff.mono_target_l (xt k kX)⟩)
    obtain_dep ⟨v,_,Bv⟩ := ef₀.1.1.2.2 B hB
    obtain_dep ⟨k₁,_,ik⟩ := hi.1.1.2.2 k kX
    obtain_dep ⟨_,D,kD,Dk⟩ := (si k k₁).mp ik
    obtain_dep ⟨_,t,_,tc,tD⟩ := (ci₀ k D).mp kD
    have BD : Rd_entry_d B D T₀ := (m₀.relation f t B D fB tD).mpr ⟨k,uf.base.top,fun y hy =>
      ⟨y,xt k kX y hy,k,kX,(fs y y).mpr ⟨hy,rfl⟩,tc y hy,(mx.2 y k).mpr ⟨xt k kX y hy,kX,hy⟩⟩⟩
    have vk := ((wc₀.2 D k₁ Dk).2.2 v).mpr ⟨B,hB,BD,Bv⟩
    have ordK := hi.ordinal_l Z hw xt tx mx ex ik hk
    have sub : M.MemberSubset k v := by
      intro x xk
      obtain_dep ⟨A,hA,as⟩ := tail x xk
      obtain_dep ⟨x₁,_,ix⟩ := hi.1.1.2.2 x (xt k kX x xk)
      obtain_dep ⟨_,E,xE,Ex⟩ := (si x x₁).mp ix
      obtain_dep ⟨_,r,_,rc,rE⟩ := (ci₀ x E).mp xE
      have EB : Rd_entry_d E B T₀ := (m₀.relation r f E B rE fB).mpr ⟨A,hA,fun y hy => by
        obtain_dep ⟨yk,xy⟩ := (as y).mp hy
        exact ⟨x,xt k kX x xk,y,xt k kX y yk,rc y yk,(fs y y).mpr ⟨yk,rfl⟩,
          (mx.2 x y).mpr ⟨xt k kX x xk,xt k kX y yk,xy⟩⟩⟩
      exact ordinal_down_l kp (hk.mem xk) (ordK.mem vk) (hi.ordinal_le_l Z hw xt tx mx ex ix (hk.mem xk))
        (((wc₀.2 B v Bv).2.2 x₁).mpr ⟨E,ei₀.1.1.output_mem_of_pairMember xE,EB,Ex⟩)
    have uX := j.1.1.input_mem_of_pairMember uu
    have UY := j.1.1.output_mem_of_pairMember uu
    let y₀ : Nonempty {a // M.mem a Y} := ⟨⟨κ,κY⟩⟩
    have internalU : Nm_measure_d (M := smdl_structure_l I (R := S) my.1.2.1) ⟨κ,κY⟩ ⟨U,UY⟩ := by
      transferₛ from (nm_measure_transitive_l Z.1 yt κY UY subsets measure)
        via [smem_formula_l I my y₀] using [rfl, rfl]
    have internalu := (nm_measure_map_l Z hw xt yt mx my j
      (k := ⟨k,kX⟩) (u := ⟨u,uX⟩) kk uu).mpr internalU
    obtain_dep ⟨u₁,_,iu⟩ := hi.1.1.2.2 u uX
    let k' : (smdl_structure_l I (R := R₁) ex.1.2.1).Domain := ⟨k₁,hi.1.1.output_mem_of_pairMember ik⟩
    let u' : (smdl_structure_l I (R := R₁) ex.1.2.1).Domain := ⟨u₁,hi.1.1.output_mem_of_pairMember iu⟩
    have m' := (nm_measure_map_l Z hw xt tx mx ex hi
      (k := ⟨k,kX⟩) (u := ⟨u,uX⟩) (k' := k') (u' := u') ik iu).mp internalu
    exact_pack ⟨k',u',ik,iu,by balance [ordinal_down_l] ,m'⟩

  · intro V rank
    -- 目标中的低秩前驱是常值。回拉“某纤维为大集”这一有界断言，
    -- 得到源自己的常值及见证集，再识别源商中的前驱。
    have pre {x x' D E} (xx : Rd_entry_d x x' π) (xV : M.mem x' V)
        (xD : Rd_entry_d x D i₀) (hE : M.mem E C₀) (ED : Rd_entry_d E D T₀) :
        ∃ y, M.mem y x ∧ Rd_entry_d y E i₀ := by
      obtain_dep ⟨f,fE⟩ := (m₀.map.range E).mp hE
      obtain_dep ⟨_,t,ht,tc,tD⟩ := (ci₀ x D).mp xD
      have hf := m₀.map.projection.input_mem_of_pairMember fE
      obtain_dep ⟨f',_,ff⟩ := j.1.1.2.2 f ((g f).mp hf).1
      obtain_dep ⟨t',_,tt⟩ := j.1.1.2.2 t ((g t).mp ht).1
      have kf := (ke f f').mpr ⟨hf,ff⟩
      have kt := (ke t t').mpr ⟨ht,tt⟩
      obtain_dep ⟨E',_,fE'⟩ := m₁.map.projection.2.2 f' (hK.output_mem_of_pairMember kf)
      obtain_dep ⟨D',_,tD'⟩ := m₁.map.projection.2.2 t' (hK.output_mem_of_pairMember kt)
      have ED' := (ee.relation_l I Z hw m₀.code m₁.code (lift f f' E E' kf fE fE')
        (lift t t' D D' kt tD tD')).mp ED
      let rep (r : M.Domain) (hr : M.mem r H) : Nu_rep_m I κ :=
        ⟨r,(fn0_function_l kp (m₁.map.functions r hr)).1,(fn0_function_l kp (m₁.map.functions r hr)).2.1⟩
      let F := rep f' (hK.output_mem_of_pairMember kf)
      let T := rep t' (hK.output_mem_of_pairMember kt)
      have ct : Nu_const_d I x' T := constant xx tt tc
      have member : nu_member_d I measure.ultra.1 (nu_class_l I measure.ultra.1 F)
          (nu_class_l I measure.ultra.1 T) := by
        apply (nu_class_member_l I measure.ultra.1 F T).mpr
        obtain_dep ⟨A,hA,s⟩ := (m₁.relation f' t' E' D' fE' tD').mp ED'
        exact ⟨A,hA,fun v hv => by
          obtain_dep ⟨y,_,z,_,vy,vz,yz⟩ := s v hv
          exact ⟨y,z,vy,vz,((my.2 y z).mp yz).2.2⟩⟩
      obtain_dep ⟨z,zx,r,constant,eq⟩ := (nu_rank_pred_l Z hZFC hw wκ hκ measure.ultra
        measure.nonprincipal measure.complete rank xV ⟨T,ct,rfl⟩ _).mp member
      obtain_dep ⟨A,hA,values⟩ := (nu_class_eq_l I measure.ultra.1 r F).mp eq
      have av v (hv : M.mem v A) : Rd_entry_d v z f' := by
        obtain_dep ⟨s,t,vs,vt,rfl⟩ := values v hv
        exact r.function.2 v s z vs (constant v (measure.ultra.1.1 A hA v hv)) ▸ vt
      have fiber : Nm_large_fiber_d f u x := by
        have rhs : Nm_large_fiber_d f' U x' := ⟨z,zx,A,hA,av⟩
        transferₛ from rhs via j using [ff, uu, xx]
      obtain_dep ⟨y,yx,B,hB,byf⟩ := fiber
      have yX := xt x (j.1.1.input_mem_of_pairMember xx) y yx
      obtain_dep ⟨L,_,yL⟩ := ei₀.1.1.2.2 y yX
      obtain_dep ⟨_,r,_,rc,rL⟩ := (ci₀ y L).mp yL
      have eq := (rp_kernel_l I Z.1 uf.base m₀.map fE rL).mpr ⟨B,hB,fun v hv =>
        ⟨y,yX,byf v hv,rc v (uf.base.bounds B hB v hv)⟩⟩
      exact ⟨y,yx,eq.symm ▸ yL⟩
    -- 用返回图和后继图写出固定点断言，在背景内部作集合归纳。
    let ψ : UnarySchema 3 := { code := closedₛ nm_fix_m (.bound 1) (.bound 2) (.bound 3) .newest }
    let η : Env M 3 := ⟨Fin.cases π (Fin.cases V (fun _ => i)),fun _ => i⟩
    have sat x : ψ.denote η x ↔ Nm_fix_d π V i x := readₛ nm_fix_sat_l Z.1 ..
    have all x := ZF.mem_ind_l M Z I ψ η (by
      intro x ih
      apply (sat x).mpr
      intro x' xx xV
      have xX := j.1.1.input_mem_of_pairMember xx
      obtain_dep ⟨D,hD,xD⟩ := ei₀.1.1.2.2 x xX
      obtain_dep ⟨r,_,Dr⟩ := ef₀.1.1.2.2 D hD
      have fix y (hy : M.mem y x) : Rd_entry_d y y i := by
        obtain_dep ⟨y',_,yy⟩ := j.1.1.2.2 y (xt x xX y hy)
        have yx := (j.member_l I Z hw mx my yy xx).mp hy
        exact (sat y).mp (ih y hy) y' yy (v_transitive_l I rank x' xV y' yx)
      have eq : r = x := Z.1.eq_of_same_members r x (fun z => by
        constructor
        · intro zr
          obtain_dep ⟨E,hE,ED,Ez⟩ := ((wc₀.2 D r Dr).2.2 z).mp zr
          obtain_dep ⟨y,yx,yE⟩ := pre xx xV xD hE ED
          have yz := (si y z).mpr ⟨xt x xX y yx,E,yE,Ez⟩
          exact (hi.1.1.1.2 y y z (fix y yx) yz) ▸ yx
        · intro zx
          exact (hi.member_l I Z hw mx ex (fix z zx) ((si x r).mpr ⟨xX,D,xD,Dr⟩)).mp zx)
      exact (si x x).mpr ⟨xX,D,xD,eq ▸ Dr⟩) x
    exact fun x => (sat x).mp (all x)

end YesMetaZFC.SetTheory.LargeCardinal
