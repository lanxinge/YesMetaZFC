import YesMetaZFC.Model.Forcing.Collapse.ProductCoordinates
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName
import YesMetaZFC.Model.Forcing.Homogeneous.HOD
import YesMetaZFC.Model.Forcing.Ground.FilterSet
import YesMetaZFC.Model.Forcing.Ground.SubsetOrder
import YesMetaZFC.Model.Forcing.Ground.TreeShift
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 两条有限条件实际产生坍缩自同构

交换由原两条条件编码，在它们共同定义域外固定每个字母。
同一作用保持任意内部长度、反向包含和空条件，平方为恒等。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ fs_val_total_l {p q X i x}
    (hp : ∀ i a, Entry_d M i a p → M.mem a X)
    (hq : ∀ i a, Entry_d M i a q → M.mem a X) (hx : M.mem x X) :
    ∃ y, M.mem y X ∧ Fs_val_d p q i x y := by
  classical
  by_cases h : ∃ a b, Entry_d M i a p ∧ Entry_d M i b q
  · obtain_dep ⟨a,b,ia,ib⟩ := h
    by_cases ha : x = a
    · exact ⟨b,hq i b ib,Or.inl ⟨a,b,ia,ib,Or.inl ⟨ha,rfl⟩⟩⟩
    · by_cases hb : x = b
      · exact ⟨a,hp i a ia,Or.inl ⟨a,b,ia,ib,Or.inr (Or.inl ⟨hb,rfl⟩)⟩⟩
      · exact ⟨x,hx,Or.inl ⟨a,b,ia,ib,Or.inr (Or.inr ⟨ha,hb,rfl⟩)⟩⟩
  · exact ⟨x,hx,Or.inr ⟨h,rfl⟩⟩

theoremₛ Fs_swap_d.unique_l (hE : Extensional M) {p q s t u : M.Domain}
    (h : Fs_swap_d p q s t) (k : Fs_swap_d p q s u) : t = u := by
  have sub {t u} (h : Fs_swap_d p q s t) (k : Fs_swap_d p q s u) z (hz : M.mem z t) : M.mem z u := by
    obtain_dep ⟨i,y,c⟩ := h.1 z hz
    obtain_dep ⟨v,cv,hv⟩ := (k.2 i y).mpr ((h.2 i y).mp ⟨z,c,hz⟩)
    exact kpair_unique_l M hE cv c ▸ hv
  exact hE.eq_of_same_members t u fun z => ⟨sub h k z,sub k h z⟩

omit hZF in
theoremₛ Fs_swap_d.mono_l {p q s t u v}
    (h) (k : Fs_swap_d p q u v)
    (sub : M.MemberSubset s u) (hE) : M.MemberSubset t v := by
  intro z hz
  obtain_dep ⟨i,y,c⟩ := h.1 z hz
  obtain_dep ⟨x,⟨w,cw,hw⟩,xy⟩ := (h.2 i y).mp ⟨z,c,hz⟩
  obtain_dep ⟨z',cz,hz'⟩ := (k.2 i y).mpr ⟨x,⟨w,cw,sub w hw⟩,xy⟩
  exact kpair_unique_l M hE cz c ▸ hz'

/-- 有限初段函数在 ω 定义域下直接构成部分函数。 -/
private theoremₛ isSetFn_to_pfn_l {ω X n s} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (fs : M.IsSetFunctionFromTo I s n X) : Pfn_d I ω X s :=
  ⟨fs.1,fun _ _ vx => ⟨hw.transitive (ZF.modelsKP hZF) n hn _ (fs.input_mem_of_pairMember vx),
    fs.output_mem_of_pairMember vx⟩⟩

/-- 从乘积条件的单条坐标读取有限初段部分函数。 -/
private theoremₛ fp_coord_pfn_l {ω A i κ m p a} (hw : M.IsOmega ω)
    (fa : M.IsSetFunction I A) (iκ : Entry_d M i κ A) (fp : Fp_at_d I ω A m p)
    (ia : Entry_d M i a p) : Pfn_d I ω κ a := by
  obtain_dep ⟨δ,l,iδ,hl,ga⟩ := fp.coordinates i a ia
  exact fa.2 i δ κ iδ iκ ▸ isSetFn_to_pfn_l hZF hw hl ga

/-- 逐行交换图在可逆单值行关系下直接给出逆关系。 -/
private theoremₛ swap_graph_inverse_l {s t : M.Domain} {Row : M.Domain → M.Domain → M.Domain → Prop}
    (fs : M.IsSetFunction I s)
    (ht : ∀ i y, Entry_d M i y t ↔ ∃ x, Entry_d M i x s ∧ Row i x y)
    (witness : ∀ i x, Entry_d M i x s → ∃ y, Entry_d M i y t ∧ Row i y x)
    (rev : ∀ i x y, Entry_d M i x s → Row i x y → Row i y x)
    (uniq : ∀ {i y z x}, Row i y z → Row i y x → z = x) :
    M.IsSetRelation I s ∧ ∀ i x, Entry_d M i x s ↔ ∃ y, Entry_d M i y t ∧ Row i y x := by
  refine ⟨fs.1,fun i x => ⟨fun ix => witness i x ix,fun ⟨y,iy,yx⟩ => ?_⟩⟩
  obtain_dep ⟨z,iz,zy⟩ := (ht i y).mp iy
  exact (uniq (rev i z y iz zy) yx) ▸ iz

/-- 由对称单值关系图直接构造集合强迫自同构与逆图。 -/
private theoremₛ aut_of_swap_rel_l {D R F : M.Domain}
    (Swap : M.Domain → M.Domain → Prop)
    (fn : M.IsSetFunctionFromTo I F D D)
    (edges : ∀ s t, Entry_d M s t F ↔ M.mem s D ∧ Swap s t)
    (unique : ∀ {s t u}, Swap s t → Swap s u → t = u)
    (pick : ∀ t, M.mem t D → ∃ s, M.mem s D ∧ Swap t s)
    (symm : ∀ {s t}, M.mem s D → Swap s t → Swap t s)
    (mono : ∀ {s t u v}, M.mem s D → M.mem t D → M.mem u D → M.mem v D →
      Swap s t → Swap u v → Entry_d M s u R → Entry_d M t v R) :
    Aut_d M D R D F ∧ ∀ s t, Entry_d M s t F → Entry_d M t s F := by
  have rev {s t} (st : M.PairMember I s t F) : Entry_d M t s F :=
    (edges t s).mpr ⟨fn.output_mem_of_pairMember st,symm (fn.input_mem_of_pairMember st) ((edges s t).mp st).2⟩
  refine ⟨aut_of_bij_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) ⟨⟨fn,?_⟩,?_⟩ ?_ ?_,fun _ _ => rev⟩
  · intro s t u su tu
    exact unique ((edges u s).mp (rev su)).2 ((edges u t).mp (rev tu)).2
  · intro t ht
    obtain_dep ⟨s,hs,ts⟩ := pick t ht
    exact ⟨s,hs,rev ((edges t s).mpr ⟨ht,ts⟩)⟩
  · intro s u t v st uv
    exact ⟨fun su => mono (fn.input_mem_of_pairMember st) (fn.output_mem_of_pairMember st)
        (fn.input_mem_of_pairMember uv) (fn.output_mem_of_pairMember uv)
        ((edges s t).mp st).2 ((edges u v).mp uv).2 su,
      fun tv => mono (fn.output_mem_of_pairMember st) (fn.input_mem_of_pairMember st)
        (fn.output_mem_of_pairMember uv) (fn.input_mem_of_pairMember uv)
        ((edges t s).mp (rev st)).2 ((edges v u).mp (rev uv)).2 tv⟩
  · intro s t st
    exact iff_of_false (fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ fn.input_mem_of_pairMember st))
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ fn.output_mem_of_pairMember st))

/-- 由条件图自同构与保块类型性质组装保长度全乘积自同构与逆关系。 -/
private theoremₛ fp_product_swap_aut_l {ω A P R F} (product : Fp_product_d hZF ω A P R)
    (S : M.Domain → M.Domain → Prop)
    (fn : M.IsSetFunctionFromTo I F P P)
    (edges : ∀ s t, Entry_d M s t F ↔ M.mem s P ∧ S s t)
    (uniq : ∀ {s t u}, S s t → S s u → t = u)
    (pick : ∀ s, M.mem s P → ∃ t, M.mem t P ∧ S s t)
    (step : ∀ {m s}, Fp_at_d I ω A m s → ∃ t, Fp_at_d I ω A m t ∧ S s t)
    (inv : ∀ {m s t}, Fp_at_d I ω A m s → Fp_at_d I ω A m t → S s t → S t s)
    (le : ∀ {m s t u v}, Fp_at_d I ω A m s → Fp_at_d I ω A m t →
      S s t → S u v → Fp_le_d I s u → Fp_le_d I t v) :
    Fp_aut_d I P R F ∧ (∀ s t, Entry_d M s t F → Entry_d M t s F) := by
  have typed {m s t} (fs : Fp_at_d I ω A m s) (st : Entry_d M s t F) : Fp_at_d I ω A m t := by
    obtain_dep ⟨u, fu, su⟩ := step fs
    exact uniq su ((edges s t).mp st).2 ▸ fu
  obtain_dep ⟨aut, rev⟩ := aut_of_swap_rel_l hZF S fn edges (fun h k => uniq h k) pick
    (fun hs h => by
      obtain_dep ⟨_, _, fs⟩ := (product.conditions _).mp hs
      obtain_dep ⟨t, ft, st⟩ := step fs
      exact inv fs (uniq st h ▸ ft) h)
    (fun hs ht hu hv su uv r => (product.order _ _).mpr ⟨ht, hv, by
      obtain_dep ⟨m, _, fs⟩ := (product.conditions _).mp hs
      obtain_dep ⟨t', ft, st'⟩ := step fs
      exact le fs (uniq st' su ▸ ft) su uv ((product.order _ _).mp r).2.2⟩)
  exact ⟨⟨aut, fun _ _ _ st => by
    obtain_dep ⟨_, _, fs⟩ := (product.conditions _).mp (aut.domain _ _ st).1
    have ft := typed fs st
    exact ⟨fun dom => fs.domain.eq hZF.1 dom ▸ ft.domain, fun dom => ft.domain.eq hZF.1 dom ▸ fs.domain⟩⟩, rev⟩

/-- 逐位置交换图升级为 `Fp_at_d` 条件的统一收尾引理。 -/
private theoremₛ fp_at_of_row_graph_l {ω A m s t W}
    {Row : M.Domain → M.Domain → M.Domain → Prop}
    (fs : Fp_at_d I ω A m s) (fn : M.IsSetFunctionFromTo I t m W)
    (graph : ∀ i y, Entry_d M i y t ↔ M.mem i m ∧ ∃ x, Entry_d M i x s ∧ Row i x y)
    (step : ∀ {i x κ j}, Entry_d M i x s → Entry_d M i κ A → M.mem j ω →
      M.IsSetFunctionFromTo I x j κ → ∀ y, Row i x y → M.IsSetFunctionFromTo I y j κ) :
    Fp_at_d I ω A m t ∧ M.IsSetRelation I t ∧
      ∀ i y, Entry_d M i y t ↔ ∃ x, Entry_d M i x s ∧ Row i x y := by
  have entries i y : Entry_d M i y t ↔ ∃ x, Entry_d M i x s ∧ Row i x y :=
    (graph i y).trans ⟨And.right,fun h => ⟨h.elim fun x hx => (fs.domain i).mpr ⟨x,hx.1⟩,h⟩⟩
  refine ⟨⟨fn.1,fn.2.1,fun i y iy => ?_⟩,fn.1.1,entries⟩
  obtain_dep ⟨x,ix,xy⟩ := (entries i y).mp iy
  obtain_dep ⟨κ,j,iκ,hj,fx⟩ := fs.coordinates i x ix
  exact ⟨κ,j,iκ,hj,step ix iκ hj fx y xy⟩

/-- 逐行单调的交换关系保持全乘积前缀偏序 `Fp_le_d`。 -/
private theoremₛ fp_swap_le_l {ω A m s t u v} {Row : M.Domain → M.Domain → M.Domain → Prop}
    (fs : Fp_at_d I ω A m s) (ft : Fp_at_d I ω A m t)
    (st : ∀ k x, Entry_d M k x t ↔ ∃ y, Entry_d M k y s ∧ Row k y x)
    (uv : ∀ k x, Entry_d M k x v ↔ ∃ y, Entry_d M k y u ∧ Row k y x)
    (mono : ∀ k y z w r, Entry_d M k w s → Entry_d M k y u →
      Row k y z → Row k w r → M.MemberSubset y w → M.MemberSubset z r)
    (le : Fp_le_d I s u) : Fp_le_d I t v := by
  intro k z kz
  obtain_dep ⟨y,ky,yz⟩ := (uv k z).mp kz
  obtain_dep ⟨w,kw,yw⟩ := le k y ky
  obtain_dep ⟨r,kr⟩ := (ft.domain k).mp ((fs.domain k).mpr ⟨w,kw⟩)
  obtain_dep ⟨w',kw',wr⟩ := (st k r).mp kr
  exact ⟨r,kr,mono k y z w r kw ky yz (fs.function.2 k w' w kw' kw ▸ wr) yw⟩

/-- 单次作用的图由替换取得；这里保留任意集合长度，尚不用内部有限性。 -/
theoremₛ fs_swap_exists_l {ω X p q n s}
    (hp : Pfn_d I ω X p) (hq : Pfn_d I ω X q) (hs : M.IsSetFunctionFromTo I s n X) :
    ∃ t, M.IsSetFunctionFromTo I t n X ∧ Fs_swap_d p q s t := by
  letₛ t := ⟪i ∈ n ↦ y ∈ X | ∃ x, Entry_d(i, x, s) ∧ Fs_val_d(p, q, i, x, y)⟫ using I with ft, graph
  case total =>
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := hs.2.2 i hi
    obtain_dep ⟨y,_,xy⟩ := fs_val_total_l (fun i a ia => (hp.2 i a ia).2)
      (fun i a ia => (hq.2 i a ia).2) hx
    exact ⟨y,⟨x,ix,xy⟩⟩
  case unique =>
    intro i _ y z hy hz
    obtain_dep ⟨x,ix,xy⟩ := hy
    obtain_dep ⟨a,ia,az⟩ := hz
    have eq := hs.1.2 i x a ix ia
    subst a
    balance [Fs_val_d.unique_l hp.1.2 hq.1.2]
  case bound =>
    intro i y _ hy
    obtain_dep ⟨x,ix,xy⟩ := hy
    obtain_dep ⟨z,hz,xz⟩ := fs_val_total_l (fun i a ia => (hp.2 i a ia).2)
      (fun i a ia => (hq.2 i a ia).2) (hs.output_mem_of_pairMember ix)
    exact (Fs_val_d.unique_l hp.1.2 hq.1.2 xz xy) ▸ hz
  refine ⟨t,ft,ft.1.1,fun i y => (graph i y).trans ?_⟩
  exact ⟨And.right,fun h => ⟨h.elim fun _ hx => hs.input_mem_of_pairMember hx.1,h⟩⟩

theoremₛ Fs_swap_d.inverse_l {ω X p q n s t}
    (hp : Pfn_d I ω X p) (hq : Pfn_d I ω X q)
    (hs h) : Fs_swap_d p q t s :=
  swap_graph_inverse_l hZF hs.1 h.2
    (fun i x ix => by
      obtain_dep ⟨y,_,xy⟩ := fs_val_total_l (fun i a ia => (hp.2 i a ia).2)
        (fun i a ia => (hq.2 i a ia).2) (hs.output_mem_of_pairMember ix)
      exact ⟨y,(h.2 i y).mpr ⟨x,ix,xy⟩,xy.symm_l⟩)
    (fun _ _ _ _ h => h.symm_l)
    (fun h₁ h₂ => Fs_val_d.unique_l hp.1.2 hq.1.2 h₁ h₂)

/-- 内部有限初段条件上的实际自同构，完整保存每条条件的长度。 -/
theoremₛ fseq_swap_l {ω X B R p q} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω X B)
    (order : ∀ s t, Entry_d M s t R ↔ M.mem s B ∧ M.mem t B ∧ M.MemberSubset t s)
    (hp : M.mem p B) (hq : M.mem q B) :
    ∃ F, Aut_d M B R B F ∧
      (∀ s t, Entry_d M s t F ↔ M.mem s B ∧ Fs_swap_d p q s t) ∧
      (∀ s t, Entry_d M s t F → Entry_d M t s F) ∧
      (∀ n s t, M.IsSetFunctionFromTo I s n X → Entry_d M s t F → M.IsSetFunctionFromTo I t n X) ∧
      ∀ e, (∀ x, ¬ M.mem x e) → Entry_d M e e F := by
  have pfn {s} (hs : M.mem s B) : Pfn_d I ω X s := by
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
    exact isSetFn_to_pfn_l hZF hw hn fs
  have swap := fun {n s} (fs : M.IsSetFunctionFromTo I s n X) =>
    fs_swap_exists_l hZF (pfn hp) (pfn hq) fs
  have pick s (hs : M.mem s B) : ∃ t, M.mem t B ∧ Fs_swap_d p q s t := by
    obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
    obtain_dep ⟨t,ft,st⟩ := swap fs
    exact ⟨t,(space t).mpr ⟨n,hn,ft⟩,st⟩
  letₛ F := ⟪s ∈ B ↦ t ∈ B | Fs_swap_d(p, q, s, t)⟫ using I with fn, edges
  case unique => exact fun _ _ _ _ hs ht => hs.unique_l hZF.1 ht
  case bound =>
    intro s t hs st
    obtain_dep ⟨u,hu,su⟩ := pick s hs
    exact su.unique_l hZF.1 st ▸ hu
  obtain_dep ⟨aut,rev⟩ := aut_of_swap_rel_l hZF (Fs_swap_d p q) fn edges
    (fun h k => h.unique_l hZF.1 k) pick
    (fun hs h => by obtain_dep ⟨_,_,fs⟩ := (space _).mp hs; exact h.inverse_l hZF (pfn hp) (pfn hq) fs)
    (fun _ ht _ hv su uv r => (order _ _).mpr ⟨ht,hv,uv.mono_l su ((order _ _).mp r).2.2 hZF.1⟩)
  refine_pack ⟨F,aut,edges,rev,?_,?_⟩
  · intro n s t fs st
    obtain_dep ⟨u,fu,su⟩ := swap fs
    exact su.unique_l hZF.1 ((edges s t).mp st).2 ▸ fu
  · intro e he
    have seq := Structure.IsSequenceOfLength.empty I he
    have fe : M.IsSetFunctionFromTo I e e X := ⟨seq.2.1,seq.2.2,fun x hx => (he x hx).elim⟩
    obtain_dep ⟨o,ho,hoω⟩ := hw.1.1
    have eq := hZF.1.eq_of_same_members o e (fun x => iff_of_false (ho x) (he x))
    refine (edges e e).mpr ⟨(space e).mpr ⟨e,eq ▸ hoω,fe⟩,seq.2.1.1,?_⟩
    exact fun i y => ⟨fun ⟨v,_,hv⟩ => (he v hv).elim,fun ⟨_,⟨v,_,hv⟩,_⟩ => (he v hv).elim⟩


end YesMetaZFC.Model.Forcing.Internal

/-! ## 有限初段坍缩的弱齐性

在公共位置交换两条条件的值后，所得条件逐项相容。
内部自然数长度可比，故较长条件就是共同加强；无需字母表的基数性。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ fseq_whom_l {ω X B R} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω X B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p) :
    Whom_d M B R B := by
  intro p q hp _ hq _
  obtain_dep ⟨n,hn,fp⟩ := (space p).mp hp
  obtain_dep ⟨m,hm,fq⟩ := (space q).mp hq
  obtain_dep ⟨F,aut,edges,_,lengths,_⟩ := fseq_swap_l hZF hw space order hp hq
  obtain_dep ⟨s,ps⟩ := aut.total p hp
  have hs := (aut.domain p s ps).2
  have fs := lengths n p s fp ps
  have agree i x y (ix : Entry_d M i x s) (iy : Entry_d M i y q) : x = y := by
    obtain_dep ⟨a,ia,ax⟩ := ((edges p s).mp ps).2.2 i x |>.mp ix
    exact Fs_val_d.unique_l fp.1.2 fq.1.2 ax (Or.inl ⟨a,y,ia,iy,Or.inl ⟨rfl,rfl⟩⟩)
  have sub {a b k l} (fa : M.IsSetFunctionFromTo I a k X) (fb : M.IsSetFunctionFromTo I b l X)
      (agree : ∀ i x y, Entry_d M i x a → Entry_d M i y b → x = y)
      (kl : M.MemberSubset k l) : M.MemberSubset a b := by
    intro z hz
    obtain_dep ⟨i,x,c⟩ := fa.1.1 z hz
    have ix : Entry_d M i x a := ⟨z,c,hz⟩
    obtain_dep ⟨y,_,iy⟩ := fb.2.2 i (kl i (fa.input_mem_of_pairMember ix))
    have eq := agree i x y ix iy
    obtain_dep ⟨v,cv,hv⟩ := eq.symm ▸ iy
    exact (I).unique cv c ▸ hv
  have compare : M.MemberSubset n m ∨ M.MemberSubset m n := by
    rcases (hw.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare n hn m hm with eq | lt | gt
    · exact Or.inl fun i hi => (eq i).mp hi
    · exact Or.inl ((hw.members_areOrdinals (ZF.modelsKP hZF) m hm).transitive n lt)
    · exact Or.inr ((hw.members_areOrdinals (ZF.modelsKP hZF) n hn).transitive m gt)
  refine ⟨F,s,aut,ps,?_⟩
  rcases compare with nm | mn
  · exact ⟨q,subset_below_l hZF order hs hq (sub fs fq agree nm),(order q q).mpr ⟨hq,hq,fun _ h => h⟩⟩
  · exact ⟨s,subset_below_l hZF order hs hs (fun _ h => h),
      (order s q).mpr ⟨hs,hq,sub fq fs (fun i x y ix iy => (agree i y x iy ix).symm) mn⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 泛型坍缩满足指定有限条件且保持扩张

先从同一泛型中取得足够长的原条件，再在给定条件的有限定义域内交换各位置的值。
新泛型接受指定条件，运输名字与原名字给出同一扩张中的对应值。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

/-- 原泛型中确有覆盖给定有限定义域的条件；不使用外部有限枚举。 -/
theoremₛ fseq_generic_cover_l {ω X B R p} (hw : M.IsOmega ω)
    (space : Fseq_space_d I ω X B)
    (order : ∀ s t, Entry_d M s t R ↔ M.mem s B ∧ M.mem t B ∧ M.MemberSubset t s)
    {G} (generic : Generic_d M B R B G) (hp : M.mem p B) :
    ∃ q, G q ∧ ∀ i x, Entry_d M i x p → ∃ y, Entry_d M i y q := by
  classical
  obtain_dep ⟨n,hn,fp⟩ := (space p).mp hp
  by_cases inh : ∃ x, M.mem x X
  · obtain_dep ⟨q,hq,y,ny⟩ := fseq_generic_input_l hZF hw space order generic inh hn
    obtain_dep ⟨m,hm,fq⟩ := (space q).mp (generic.proper q hq).1
    refine ⟨q,hq,fun i x ix => ?_⟩
    exact (fq.2.2 i ((hw.members_areOrdinals (ZF.modelsKP hZF) m hm).transitive n
      (fq.input_mem_of_pairMember ny) i (fp.input_mem_of_pairMember ix))).imp fun _ hy => hy.2
  · obtain_dep ⟨q,hq⟩ := generic.inhabited
    exact ⟨q,hq,fun _ x ix => (inh ⟨x,fp.output_mem_of_pairMember ix⟩).elim⟩

/-- 由位置覆盖导出交换后条件对目标条件的包含关系。 -/
private theoremₛ fseq_swap_cover_sub_l {ω X B p q t}
    (space : Fseq_space_d I ω X B) (hp : M.mem p B) (swapped : Fs_swap_d q p q t)
    (cover : ∀ i x, Entry_d M i x p → ∃ a, Entry_d M i a q) : M.MemberSubset p t := by
  intro z hz
  obtain_dep ⟨_,_,fp⟩ := (space p).mp hp
  obtain_dep ⟨i,x,c⟩ := fp.1.1 z hz
  have ix : Entry_d M i x p := ⟨z,c,hz⟩
  obtain_dep ⟨a,ia⟩ := cover i x ix
  obtain_dep ⟨z',cz,hz'⟩ := (swapped.2 i x).mpr ⟨a,ia,Or.inl ⟨a,x,ia,ix,Or.inl ⟨rfl,rfl⟩⟩⟩
  exact (I).unique cz c ▸ hz'

/-- 实际有限交换令新泛型含指定条件；共同定义域外的每个位置逐字固定。 -/
theoremₛ fseq_retarget_l .. (hw space) (O : Cond_order_d M B R B)
    (order) (generic hp) :
    ∃ F, Aut_d M B R B F ∧ Generic_d M B R B (Pull_generic_d M F G) ∧
      Pull_generic_d M F G p ∧
      (∀ s t i x, Entry_d M s t F → ¬ (∃ y, Entry_d M i y p) →
        (Entry_d M i x t ↔ Entry_d M i x s)) ∧
      ∃ e : (extension_l M hZF B R B (Pull_generic_d M F G)).Domain →
          (extension_l M hZF B R B G).Domain,
        (∀ a b, (extension_l M hZF B R B (Pull_generic_d M F G)).mem a b ↔
          (extension_l M hZF B R B G).mem (e a) (e b)) ∧
        Function.Injective e ∧ Function.Surjective e ∧
        (∀ x a, Gval_d M B R B (Pull_generic_d M F G) x a ↔ Gval_d M B R B G x (e a)) ∧
        ∀ a s t, Qval_d M B R B (Pull_generic_d M F G) s a → Nmap_d M F s t →
          Qval_d M B R B G t (e a) := by
  obtain_dep ⟨q,hq,cover⟩ := fseq_generic_cover_l hZF hw space order generic hp
  obtain_dep ⟨F,aut,edges,inverse,_,_⟩ := fseq_swap_l hZF hw space order (generic.proper q hq).1 hp
  obtain_dep ⟨t,qt⟩ := aut.total q (generic.proper q hq).1
  have sub := fseq_swap_cover_sub_l hZF space hp ((edges q t).mp qt).2 cover
  have reverse := inverse q t qt
  obtain_dep ⟨gen,e,mem,inj,onto,ground,values⟩ := aut_extension_l O hZF aut generic
  refine_pack ⟨F,aut,gen,gen.upward t p ⟨q,reverse,hq⟩ hp
    ((order t p).mpr ⟨(aut.domain q t qt).2,hp,sub⟩),?_,e,mem,inj,onto,ground,values⟩
  intro s t i x st outside
  apply ((edges s t).mp st).2.2 i x |>.trans
  constructor
  · rintro ⟨y,iy,⟨a,b,_,ib,_⟩ | ⟨_,eq⟩⟩
    · exact (outside ⟨b,ib⟩).elim
    · exact eq.symm ▸ iy
  · intro ix
    exact ⟨x,ix,Or.inr ⟨fun ⟨_,b,_,ib⟩ => outside ⟨b,ib⟩,rfl⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 在原地模型中选定有限交换图

扩张中的有限条件由地条件满覆盖。先取原泛型中的足够长条件，
在地模型内构造交换图，再搬运同一自同构，保留可供背景分离的地参数。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (hM : M.Models ZF) (hN : N.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hM) (KP.exists_pair (ZF.modelsKP hM))

theoremₛ fseq_ground_retarget_l (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω X B R p} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (space : Fseq_space_d I ω X B) (O : Cond_order_d M B R B)
    (order : ∀ s t, Entry_d M s t R ↔ M.mem s B ∧ M.mem t B ∧ M.MemberSubset t s)
    {G} (generic : Generic_d N (e B) (e R) (e B) (Em_generic_d e G)) (hp : M.mem p B) :
    ∃ F, Aut_d M B R B F ∧
      Generic_d N (e B) (e R) (e B) (Em_generic_d e (Pull_generic_d M F G)) ∧
      Pull_generic_d M F G p ∧
      ∃ v : (extension_l N hN (e B) (e R) (e B) (Em_generic_d e (Pull_generic_d M F G))).Domain →
        (extension_l N hN (e B) (e R) (e B) (Em_generic_d e G)).Domain,
        (∀ a b, (extension_l N hN (e B) (e R) (e B) (Em_generic_d e (Pull_generic_d M F G))).mem a b ↔
          (extension_l N hN (e B) (e R) (e B) (Em_generic_d e G)).mem (v a) (v b)) ∧
        Function.Injective v ∧ Function.Surjective v ∧
        (∀ x a, Gval_d N (e B) (e R) (e B) (Em_generic_d e (Pull_generic_d M F G)) x a ↔
          Gval_d N (e B) (e R) (e B) (Em_generic_d e G) x (v a)) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have O' := image_cond_order_l (ZF.modelsKP hM) hN.1 e inj full O
  have order' := image_subset_order_l (ZF.modelsKP hM) hN.1 e inj full order
  have space' := image_fseq_l hM hN e inj full hw hw' space
  obtain_dep ⟨q,⟨q₀,hq,rfl⟩,cover⟩ := fseq_generic_cover_l hN hw' space' order' generic (mem.mpr hp)
  have hqB := mem.mp (generic.proper (e q₀) ⟨q₀,hq,rfl⟩).1
  have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP hM)) hN.1
  obtain_dep ⟨F,aut,edges,inverse,_,_⟩ := fseq_swap_l hM hw space order hqB hp
  obtain_dep ⟨t,qt⟩ := aut.total q₀ hqB
  have sub := fseq_swap_cover_sub_l hM space hp ((edges q₀ t).mp qt).2 fun i x ix => by
    obtain_dep ⟨y,iy⟩ := cover (e i) (e x) ((entry i x p).mp ix)
    obtain_dep ⟨_,_,fq⟩ := (space q₀).mp hqB
    obtain_dep ⟨i',a,ia,ii,rfl⟩ := (image_entries_l e full fq.1.1 (e i) y).mp iy
    exact ⟨a,inj ii ▸ ia⟩
  have auto := image_aut_l (ZF.modelsKP hM) (ZF.modelsKP hN) e inj full aut
  have result := aut_extension_l O' hN auto generic
  rw [image_pull_l e inj full aut G] at result
  obtain_dep ⟨gen,v,vm,vi,vo,vg,_⟩ := result
  obtain_dep ⟨p',accepted,eq⟩ := gen.upward (e t) (e p) ⟨t,⟨q₀,inverse q₀ t qt,hq⟩,rfl⟩ (mem.mpr hp)
    ((entry t p R).mp ((order t p).mpr ⟨(aut.domain q₀ t qt).2,hp,sub⟩))
  exact_pack ⟨F,aut,gen,inj eq ▸ accepted,v,vm,vi,vo,vg⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 一个尾坐标上的实际乘积自同构

指定坐标使用两条原部分条件给出的逐位置值交换，所有其他坐标逐行不动。
原集合替代构造整个条件图；长度保持、平方恒等及顺序保持均从同一图证明。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Fc_row_d / fc_row_m (i a b k s t) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(k, i) ∧ fs_swap_sat_l(a, b, s, t)) ∨
    ((¬ Formula.satisfies_extensionalEq_iff_eq(k, i)) ∧ Formula.satisfies_extensionalEq_iff_eq(t, s))⟫


set_predicate Fc_swap_d / fc_swap_m (i a b s t) in M :=
  ⟪(∀ v ∈ t, ∃ k x, kpair_sat_l(v, k, x)) ∧ (∀ k x, entry_sat_l(k, x, t) ↔ ∃ y, entry_sat_l(k, y, s) ∧
    fc_row_sat_l(i, a, b, k, y, x))⟫


theoremₛ Fc_row_d.unique_l (hE : Extensional M) {i a b k s t u : M.Domain}
    (h : Fc_row_d i a b k s t) (g : Fc_row_d i a b k s u) : t = u := by
  rcases h with ⟨eq,h⟩ | ⟨ne,h⟩ <;> rcases g with ⟨eq',g⟩ | ⟨ne',g⟩ <;>
    first | exact (ne' eq).elim | exact (ne eq').elim | exact h.unique_l hE g | exact h.trans g.symm

theoremₛ Fc_swap_d.unique_l (hE) {i a b s t u : M.Domain}
    (h : Fc_swap_d i a b s t) (g : Fc_swap_d i a b s u) : t = u := by
  apply entry_ext_l M hE h.1 g.1
  intro k x
  rw [h.2,g.2]

variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fc_swap_d.le_l {ω A i a b m s t u v}
    (fs : Fp_at_d I ω A m s) (ft : Fp_at_d I ω A m t)
    (st : Fc_swap_d i a b s t) (uv : Fc_swap_d i a b u v) (le : Fp_le_d I s u) : Fp_le_d I t v :=
  fp_swap_le_l hZF fs ft st.2 uv.2 (fun _ _ _ _ _ _ _ yz wr yw => by
    rcases yz with ⟨eq,yz⟩ | ⟨ne,yz⟩ <;> rcases wr with ⟨eq',wr⟩ | ⟨ne',wr⟩ <;>
      first | exact (ne' eq).elim | exact (ne eq').elim | exact yz.mono_l wr yw hZF.1 | exact yz.symm ▸ wr.symm ▸ yw) le

variable {ω A i κ a b : M.Domain}
  (fa : M.IsSetFunction (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) A) (alphabet : Entry_d M i κ A)
  (pa : Pfn_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ a)
  (pb : Pfn_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω κ b)
include fa alphabet pa pb

theoremₛ fc_swap_exists_l .. (fs) :
    ∃ t, Fp_at_d I ω A m t ∧ Fc_swap_d i a b s t := by
  have row {k y} (ky : Entry_d M k y s) : ∃ z, Fc_row_d i a b k y z := by
    rcases Classical.em (k = i) with eq | ne
    · subst k
      obtain_dep ⟨δ,n,iδ,_,fy⟩ := fs.coordinates i y ky
      obtain_dep ⟨z,_,yz⟩ := fs_swap_exists_l hZF pa pb (fa.2 i δ κ iδ alphabet ▸ fy)
      exact ⟨z,Or.inl ⟨rfl,yz⟩⟩
    · exact ⟨y,Or.inr ⟨ne,rfl⟩⟩
  have total k (hk : M.mem k m) : ∃ z, ∃ y, Entry_d M k y s ∧ Fc_row_d i a b k y z := by
    obtain_dep ⟨y,ky⟩ := (fs.domain k).mp hk; obtain_dep ⟨z,yz⟩ := row ky; exact ⟨z,y,ky,yz⟩
  have uniq k (_ : M.mem k m) z u (hz : ∃ y, Entry_d M k y s ∧ Fc_row_d i a b k y z)
      (hu : ∃ y', Entry_d M k y' s ∧ Fc_row_d i a b k y' u) : z = u := by
    obtain_dep ⟨y,ky,yz⟩ := hz; obtain_dep ⟨y',ky',yu⟩ := hu
    exact yz.unique_l hZF.1 (fs.function.2 k y' y ky' ky ▸ yu)
  letₛ (via [total,uniq]) V :=
    ⟪k ∈ m ↦ z | ∃ y, Entry_d(k, y, s) ∧ Fc_row_d(i, a, b, k, y, z)⟫ using I
  letₛ t := ⟪k ∈ m ↦ z ∈ V | ∃ y, Entry_d(k, y, s) ∧ Fc_row_d(i, a, b, k, y, z)⟫ using I with fn, graph
  case bound => exact fun k z hk hz => (hV z).mpr ⟨k,hk,hz⟩
  exact ⟨t,fp_at_of_row_graph_l hZF fs fn graph (fun {k y δ n} ky kδ hn fy z yz => by
    rcases yz with ⟨eq,swap⟩ | ⟨_,eq⟩
    · subst k; obtain_dep ⟨u,fu,yu⟩ := fs_swap_exists_l hZF pa pb (fa.2 i δ κ kδ alphabet ▸ fy)
      exact fa.2 i δ κ kδ alphabet ▸ (yu.unique_l hZF.1 swap ▸ fu)
    · exact eq.symm ▸ fy)⟩

theoremₛ Fc_swap_d.inverse_l {m s t} (fs h) :
    Fc_swap_d i a b t s := by
  have reverse {k y z} (ky : Entry_d M k y s) (yz : Fc_row_d i a b k y z) : Fc_row_d i a b k z y := by
    rcases yz with ⟨eq,swap⟩ | ⟨ne,eq⟩
    · subst k; obtain_dep ⟨δ,_,iδ,_,fy⟩ := fs.coordinates i y ky
      exact Or.inl ⟨rfl,swap.inverse_l hZF pa pb (fa.2 i δ κ iδ alphabet ▸ fy)⟩
    · exact Or.inr ⟨ne,eq.symm⟩
  exact swap_graph_inverse_l hZF fs.function h.2
    (fun k y ky => by
      obtain_dep ⟨t',ft',st'⟩ := fc_swap_exists_l hZF fa alphabet pa pb fs
      obtain_dep ⟨z,kz⟩ := (ft'.domain k).mp ((fs.domain k).mpr ⟨y,ky⟩)
      obtain_dep ⟨y',ky',yz⟩ := (st'.2 k z).mp kz
      have yz' := fs.function.2 k y' y ky' ky ▸ yz
      exact ⟨z,(h.2 k z).mpr ⟨y,ky,yz'⟩,reverse ky yz'⟩)
    (fun _ _ _ ky => reverse ky) (fun h₁ h₂ => h₁.unique_l hZF.1 h₂)

theoremₛ fp_coordinate_swap_l {P R} (product : Fp_product_d hZF ω A P R) :
    ∃ F, Fp_aut_d I P R F ∧
      (∀ s t, Entry_d M s t F ↔ M.mem s P ∧ Fc_swap_d i a b s t) ∧
      (∀ s t, Entry_d M s t F → Entry_d M t s F) ∧
      ∀ n, ¬ M.mem i n → Fp_tail_d I n P R F := by
  have pick s (hs : M.mem s P) : ∃ t, M.mem t P ∧ Fc_swap_d i a b s t := by
    obtain_dep ⟨m, hm, fs⟩ := (product.conditions s).mp hs
    obtain_dep ⟨t, ft, st⟩ := fc_swap_exists_l hZF fa alphabet pa pb fs
    exact ⟨t, (product.conditions t).mpr ⟨m, hm, ft⟩, st⟩
  letₛ F := ⟪s ∈ P ↦ t ∈ P | Fc_swap_d(i, a, b, s, t)⟫ using I with fn, edges
  case unique => exact fun _ _ _ _ hs ht => hs.unique_l hZF.1 ht
  case bound => intro s t hs st; obtain_dep ⟨u, hu, su⟩ := pick s hs; exact su.unique_l hZF.1 st ▸ hu
  obtain_dep ⟨full, rev⟩ := fp_product_swap_aut_l hZF product (Fc_swap_d i a b) fn edges
    (fun h k => h.unique_l hZF.1 k) pick (fun fs => fc_swap_exists_l hZF fa alphabet pa pb fs)
    (fun fs _ h => h.inverse_l hZF fa alphabet pa pb fs) (fun fs ft su uv r => su.le_l hZF fs ft uv r)
  refine ⟨F, full, edges, rev, fun n outside => ⟨full, fun s t st k hk y => ?_⟩⟩
  have ne : k ≠ i := fun eq => outside (eq ▸ hk)
  have swap := ((edges s t).mp st).2
  exact ⟨fun ky => (swap.2 k y).mpr ⟨y, ky, Or.inr ⟨ne, rfl⟩⟩, fun ky => by
    obtain_dep ⟨z, kz, zy⟩ := (swap.2 k y).mp ky
    exact zy.elim (fun h => (ne h.1).elim) (fun h => h.2.symm ▸ kz)⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 同时作用于有限尾部的逐行交换

只在两条给定条件共有且位于冻结前缀之外的坐标交换字母。各行互不干扰，
可用一次模型内替代装配有限乘积作用，长度仍是模型自己的内部有限长度。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Ft_active_d / ft_active_m (n p q i a b) in M :=
  ⟪i ∉ n ∧ entry_sat_l(i, a, p) ∧ entry_sat_l(i, b, q)⟫

set_predicate Ft_row_d / ft_row_m (n p q i s t) in M :=
  ⟪(∃ a b, ft_active_sat_l(n, p, q, i, a, b) ∧ fs_swap_sat_l(a, b, s, t)) ∨
    ((¬ (∃ a b, ft_active_sat_l(n, p, q, i, a, b))) ∧ Formula.satisfies_extensionalEq_iff_eq(t, s))⟫

set_predicate Ft_swap_d / ft_swap_m (n p q s t) in M :=
  ⟪(∀ v ∈ t, ∃ i y, kpair_sat_l(v, i, y)) ∧ (∀ i y, entry_sat_l(i, y, t) ↔ ∃ x, entry_sat_l(i, x, s) ∧
    ft_row_sat_l(n, p, q, i, x, y))⟫


section Row
variable (hE : Extensional M) {n p q i : M.Domain}
  (fp : ∀ i a b, Entry_d M i a p → Entry_d M i b p → a = b)
  (fq : ∀ i a b, Entry_d M i a q → Entry_d M i b q → a = b)
include hE fp fq

omit hE in
private theoremₛ ft_row_match_l {s t u v} {R : M.Domain → M.Domain → Prop}
    (h : Ft_row_d n p q i s t) (k : Ft_row_d n p q i u v)
    (act : ∀ {a b}, Ft_active_d n p q i a b → Fs_swap_d a b s t → Fs_swap_d a b u v → R t v)
    (idle : t = s → v = u → R t v) : R t v := by
  rcases h with ⟨a,b,active,swap⟩ | ⟨no,eq⟩ <;> rcases k with ⟨c,d,active',swap'⟩ | ⟨no',eq'⟩
  · have ec := fp i c a active'.2.1 active.2.1
    have ed := fq i d b active'.2.2 active.2.2
    subst c d
    exact act active swap swap'
  · exact (no' ⟨a,b,active⟩).elim
  · exact (no ⟨c,d,active'⟩).elim
  · exact idle eq eq'

theoremₛ Ft_row_d.unique_l {s t u} (h : Ft_row_d n p q i s t) (k : Ft_row_d n p q i s u) : t = u :=
  ft_row_match_l fp fq h k (fun _ s₁ s₂ => s₁.unique_l hE s₂) (fun e₁ e₂ => e₁.trans e₂.symm)

theoremₛ Ft_row_d.mono_l {s t u v} (h) (k : Ft_row_d n p q i u v)
    (sub : M.MemberSubset s u) : M.MemberSubset t v :=
  ft_row_match_l fp fq h k (fun _ s₁ s₂ => s₁.mono_l s₂ sub hE) (fun e₁ e₂ => e₁.symm ▸ e₂.symm ▸ sub)
end Row

variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω A n p q l k : M.Domain} (hw : M.IsOmega ω)
  (fa : M.IsSetFunction (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) A)
  (fp : Fp_at_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω A l p)
  (fq : Fp_at_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω A k q)
include hw fa fp fq

private theoremₛ ft_parameters_l {i a b κ} (active : Ft_active_d n p q i a b) (iκ : Entry_d M i κ A) :
    Pfn_d I ω κ a ∧ Pfn_d I ω κ b :=
  ⟨fp_coord_pfn_l hZF hw fa iκ fp active.2.1,fp_coord_pfn_l hZF hw fa iκ fq active.2.2⟩

theoremₛ ft_row_exists_l {i κ m s} (iκ) (fs : M.IsSetFunctionFromTo I s m κ) :
    ∃ t, M.IsSetFunctionFromTo I t m κ ∧ Ft_row_d n p q i s t := by
  rcases Classical.em (∃ a b, Ft_active_d n p q i a b) with ⟨a,b,active⟩ | no
  · have params := ft_parameters_l hZF hw fa fp fq active iκ
    obtain_dep ⟨t,ft,st⟩ := fs_swap_exists_l hZF params.1 params.2 fs
    exact ⟨t,ft,Or.inl ⟨a,b,active,st⟩⟩
  · exact ⟨s,fs,Or.inr ⟨no,rfl⟩⟩

theoremₛ Ft_row_d.inverse_l {i κ m s t} (iκ fs) (h : Ft_row_d n p q i s t) : Ft_row_d n p q i t s := by
  rcases h with ⟨a,b,active,swap⟩ | ⟨no,eq⟩
  · have params := ft_parameters_l hZF hw fa fp fq active iκ
    exact Or.inl ⟨a,b,active,swap.inverse_l hZF params.1 params.2 fs⟩
  · exact Or.inr ⟨no,eq.symm⟩

theoremₛ ft_swap_exists_l {m s} (fs : Fp_at_d I ω A m s) : ∃ t, Fp_at_d I ω A m t ∧ Ft_swap_d n p q s t := by
  have total i (hi : M.mem i m) : ∃ y, ∃ x, Entry_d M i x s ∧ Ft_row_d n p q i x y := by
    obtain_dep ⟨x,ix⟩ := (fs.domain i).mp hi
    obtain_dep ⟨κ,_,iκ,_,fx⟩ := fs.coordinates i x ix
    obtain_dep ⟨y,_,xy⟩ := ft_row_exists_l hZF hw fa fp fq iκ fx (n := n)
    exact ⟨y,x,ix,xy⟩
  have uniq i (_ : M.mem i m) x y (hx : ∃ a, Entry_d M i a s ∧ Ft_row_d n p q i a x)
      (hy : ∃ b, Entry_d M i b s ∧ Ft_row_d n p q i b y) : x = y := by
    obtain_dep ⟨a,ia,ax⟩ := hx; obtain_dep ⟨b,ib,by₀⟩ := hy
    exact ax.unique_l hZF.1 fp.function.2 fq.function.2 (fs.function.2 i b a ib ia ▸ by₀)
  letₛ (via [total,uniq]) W := ⟪i ∈ m ↦ y | ∃ x, Entry_d(i, x, s) ∧ Ft_row_d(n, p, q, i, x, y)⟫ using I
  letₛ t := ⟪i ∈ m ↦ y ∈ W | ∃ x, Entry_d(i, x, s) ∧ Ft_row_d(n, p, q, i, x, y)⟫ using I with fn, graph
  case bound => exact fun i y hi hy => (hW y).mpr ⟨i,hi,hy⟩
  exact ⟨t,fp_at_of_row_graph_l hZF fs fn graph (fun ix iκ _ fx y xy => by
    obtain_dep ⟨z,fz,xz⟩ := ft_row_exists_l hZF hw fa fp fq iκ fx (n := n)
    exact xz.unique_l hZF.1 fp.function.2 fq.function.2 xy ▸ fz)⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 原两条乘积条件产生使尾部相容的实际自同构

并行逐行交换是有限个不交坐标作用的乘积。整个图保持长度、平方为恒等，
冻结前缀逐条不动；旧前缀一致时，交换后的两条条件有实际共同加强。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Ft_swap_d.unique_l (hE : Extensional M) {n p q s t u : M.Domain} (h : Ft_swap_d n p q s t) (k : Ft_swap_d n p q s u) : t = u :=
  entry_ext_l M hE h.1 k.1 (fun i y => (h.2 i y).trans (k.2 i y).symm)

private theoremₛ ft_inverse_l {ω A n p q l k m s t} (hw : M.IsOmega ω) (fa : M.IsSetFunction I A)
    (fp : Fp_at_d I ω A l p) (fq : Fp_at_d I ω A k q) (fs : Fp_at_d I ω A m s) (ft : Fp_at_d I ω A m t)
    (h) : Ft_swap_d n p q t s := by
  have reverse {i x y} (ix : Entry_d M i x s) (xy : Ft_row_d n p q i x y) : Ft_row_d n p q i y x := by
    obtain_dep ⟨_, _, iκ, _, fx⟩ := fs.coordinates i x ix
    exact xy.inverse_l hZF hw fa fp fq iκ fx
  exact swap_graph_inverse_l hZF fs.function h.2
    (fun i x ix => by
      obtain_dep ⟨y,iy⟩ := (ft.domain i).mp ((fs.domain i).mpr ⟨x,ix⟩)
      obtain_dep ⟨x',ix',xy⟩ := (h.2 i y).mp iy
      exact ⟨y,iy,reverse ix (fs.function.2 i x' x ix' ix ▸ xy)⟩)
    (fun _ _ _ => reverse) (fun h₁ h₂ => Ft_row_d.unique_l hZF.1 fp.function.2 fq.function.2 h₁ h₂)

private theoremₛ ft_le_l {ω A n p q m s t u v}
    (pf : M.IsSetFunction I p) (qf : M.IsSetFunction I q) (fs ft)
    (st : Ft_swap_d n p q s t) (uv : Ft_swap_d n p q u v) (le : Fp_le_d I s u) : Fp_le_d I t v :=
  fp_swap_le_l hZF fs ft st.2 uv.2
    (fun _ _ _ _ _ _ _ xy zw xz => xy.mono_l hZF.1 pf.2 qf.2 zw xz) le

theoremₛ fp_tail_swap_l {ω A P R p q n} (hw fa)
    (product : Fp_product_d hZF ω A P R) (hp : M.mem p P) (hq : M.mem q P) :
    ∃ F, Fp_tail_d I n P R F ∧
      (∀ s t, Entry_d M s t F ↔ M.mem s P ∧ Ft_swap_d n p q s t) ∧
      (∀ s t, Entry_d M s t F → Entry_d M t s F) ∧
      ∃ l, M.mem l ω ∧ ∀ s t, Entry_d M s t F → ∀ i, ¬ M.mem i l →
        ∀ x, Entry_d M i x s ↔ Entry_d M i x t := by
  obtain_dep ⟨l,hl,fp⟩ := (product.conditions p).mp hp
  obtain_dep ⟨k,_,fq⟩ := (product.conditions q).mp hq
  have pick s (hs : M.mem s P) : ∃ t, M.mem t P ∧ Ft_swap_d n p q s t := by
    obtain_dep ⟨m, hm, fs⟩ := (product.conditions s).mp hs
    obtain_dep ⟨t, ft, st⟩ := ft_swap_exists_l hZF hw fa fp fq fs (n := n)
    exact ⟨t, (product.conditions t).mpr ⟨m, hm, ft⟩, st⟩
  letₛ F := ⟪s ∈ P ↦ t ∈ P | Ft_swap_d(n, p, q, s, t)⟫ using I with fn, edges
  case unique => exact fun _ _ _ _ hs ht => hs.unique_l hZF.1 ht
  case bound => intro s t hs st; obtain_dep ⟨u, hu, su⟩ := pick s hs; exact su.unique_l hZF.1 st ▸ hu
  obtain_dep ⟨full, rev⟩ := fp_product_swap_aut_l hZF product (Ft_swap_d n p q) fn edges
    (fun h k => h.unique_l hZF.1 k) pick (fun fs => ft_swap_exists_l hZF hw fa fp fq fs (n := n))
    (fun fs ft h => ft_inverse_l hZF hw fa fp fq fs ft h)
    (fun fs ft su uv r => ft_le_l hZF fp.function fq.function fs ft su uv r)
  have fixed {s t} (st : Entry_d M s t F) (i : M.Domain) (no : ¬ ∃ a b, Ft_active_d n p q i a b) :
      ∀ x, Entry_d M i x s ↔ Entry_d M i x t := by
    have swap := ((edges s t).mp st).2
    exact fun x => ⟨fun ix => (swap.2 i x).mpr ⟨x, ix, Or.inr ⟨no, rfl⟩⟩, fun ix => by
      obtain_dep ⟨y, iy, yx⟩ := (swap.2 i x).mp ix
      exact yx.elim (fun ⟨a, b, h, _⟩ => (no ⟨a, b, h⟩).elim) (fun h => h.2.symm ▸ iy)⟩
  refine_pack ⟨F,⟨full,fun s t st i hi => fixed st i (fun ⟨_,_,h⟩ => h.1 hi)⟩,edges,rev,l,hl,?_⟩
  exact fun s t st i outside => fixed st i (fun ⟨a,_,active⟩ => outside ((fp.domain i).mpr ⟨a,active.2.1⟩))

/-- 唯一前提是被冻结坐标已相容；任意尾条件均可由原交换图变为相容。 -/
theoremₛ fp_tail_homogeneous_l {ω A P R n p q} (hw fa product hp hq) (agree : Fp_agree_d hZF n p q) :
    ∃ F s, Fp_tail_d I n P R F ∧ Entry_d M p s F ∧ Cmp_d M P R P s q := by
  obtain_dep ⟨F,tail,edges,_⟩ := fp_tail_swap_l hZF hw fa product hp hq (n := n)
  obtain_dep ⟨s,ps⟩ := tail.1.aut.total p hp
  have hs := (tail.1.aut.domain p s ps).2
  obtain_dep ⟨l,_,fp⟩ := (product.conditions p).mp hp
  obtain_dep ⟨k,_,fq⟩ := (product.conditions q).mp hq
  refine ⟨F,s,tail,ps,product.compatible_l hZF hw hs hq ?_⟩
  intro i a b ia ib j x y jx jy
  obtain_dep ⟨a₀,ia₀,row⟩ := (((edges p s).mp ps).2.2 i a).mp ia
  rcases row with ⟨a',b',active,swap⟩ | ⟨no,eq⟩
  · have ea := fp.function.2 i a' a₀ active.2.1 ia₀
    have eb := fq.function.2 i b' b active.2.2 ib
    subst a' b'
    obtain_dep ⟨_,_,_,_,fa₀⟩ := fp.coordinates i a₀ ia₀
    obtain_dep ⟨_,_,_,_,fb⟩ := fq.coordinates i b ib
    obtain_dep ⟨z,jz,zx⟩ := (swap.2 j x).mp jx
    exact Fs_val_d.unique_l fa₀.1.2 fb.1.2 zx (Or.inl ⟨z,y,jz,jy,Or.inl ⟨rfl,rfl⟩⟩)
  · have hi : M.mem i n := Classical.byContradiction (fun outside => no ⟨a₀,b,outside,ia₀,ib⟩)
    exact agree i hi a₀ b ia₀ ib j x y (eq ▸ jx) jy

end YesMetaZFC.Model.Forcing.Internal

/-! ## 尾部作用固定实数并名字与旧前缀参数及顶条件全局判定

固定旧坐标即固定旧前缀的全部名字参数；尾齐性与弱齐性把任意条件及其后缀
的力迫精确约减为旧前缀条件乃至顶条件，并与任意实际泛型扩张真值精确对应。 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Fp_tail_d.prefix_names_l {ω A P R F n C S b}
    (product : Fp_product_d hZF ω A P R) (stage : Fp_stage_d hZF ω A n C S b)
    (hn : M.mem n ω) (tail : Fp_tail_d I n P R F) :
    ∀ s, Name_d M C s → Nmap_d M F s s := by
  have section₀ := stage.stage.product_read_l hZF product hn
  have point p (hp : M.mem p C) : Entry_d M p p F := by
    obtain_dep ⟨q,pq⟩ := tail.1.aut.total p ((section₀.1 p).mp hp).1
    have hq := (section₀.1 q).mpr ⟨(tail.1.aut.domain p q pq).2,
      (tail.1.lengths n p q pq).mp ((section₀.1 p).mp hp).2⟩
    have fp := (stage.stage.conditions p).mp hp
    have fq := (stage.stage.conditions q).mp hq
    have eq : p = q := fp.function.1.eq_of_pairMember_iff hZF.1 fq.function.1 (fun i s =>
      ⟨fun is => (tail.2 p q pq i ((fp.domain i).mpr ⟨s,is⟩) s).mp is,
        fun is => (tail.2 p q pq i ((fq.domain i).mpr ⟨s,is⟩) s).mpr is⟩)
    exact eq.symm ▸ pq
  obtain_dep ⟨G,_,_,entries,restrict⟩ := tail.1.restrict_l hZF product stage hn
  have identity p q : Entry_d M p q G ↔ M.mem p C ∧ q = p := (entries p q).trans
    ⟨fun ⟨hp,pq⟩ => ⟨hp,tail.1.aut.functional p q p pq (point p hp)⟩,
      fun ⟨hp,eq⟩ => ⟨hp,eq.symm ▸ point p hp⟩⟩
  exact fun s ns => (restrict s s ns).mpr (nmap_identity_l hZF identity ns)

/-- 共用打包：将混合出现 `r` 与旧前缀 `C` 名字的参数列同时送入 `P`-名字性与尾部固定性。 -/
private theoremₛ rp_params_names_l {ω A P R r n C S b}
    (name : Rp_name_d hZF ω A P r) (product : Fp_product_d hZF ω A P R)
    (stage : Fp_stage_d hZF ω A n C S b) (hn : M.mem n ω)
    {k} {ρ : Env M k} (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) :
    (∀ i, Name_d M P (ρ.bound i)) ∧
      ∀ {F}, Fp_tail_d I n P R F → ∀ i, Nmap_d M F (ρ.bound i) (ρ.bound i) :=
  let sub : M.MemberSubset C P := fun q hq => ((stage.stage.product_read_l hZF product hn).1 q).mp hq |>.1
  ⟨fun i => (params i).elim (fun eq => eq.symm ▸ name.name) (name_conditions_mono_l sub),
    fun tail i => (params i).elim (fun eq => eq.symm ▸ name.aut_fixed_l hZF product tail.1)
      (tail.prefix_names_l hZF product stage hn (ρ.bound i))⟩

theoremₛ Rp_name_d.tail_eq_l {ω A P R r F n s p} (name : Rp_name_d hZF ω A P r)
    (product tail)
    (image : Nmap_d M F r s) (hp : M.mem p P) : Eq_force_d M P R P p s r := by
  have eq := nmap_unique_l M hZF.1 (check_ind_l M hZF) F r s r image (name.aut_fixed_l hZF product tail.1)
  exact eq.symm ▸ eq_force_refl_l (product.order_l hZF) hZF hp name.name

theoremₛ Rp_name_d.tail_forces_l {ω A P R r F n C S b} (name product stage hn tail)
    {a k} (φ : Formula a k) (closed : φ.FreeClosed) (ρ : Env M k)
    (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) {p q} (pq : Entry_d M p q F) :
    Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ q := by
  have hP := rp_params_names_l hZF name product stage hn params
  exact aut_forces_closed_l hZF tail.1.aut φ closed ρ ρ hP.1 (hP.2 tail) pq

theoremₛ Fp_tail_d.comp_l {n P R F G} (h : Fp_tail_d I n P R F) (k : Fp_tail_d I n P R G) :
    ∃ H, Fp_tail_d I n P R H ∧ ∀ p q, Entry_d M p q H ↔ ∃ s, Entry_d M p s F ∧ Entry_d M s q G := by
  obtain_dep ⟨H,aut,edges⟩ := aut_comp_l hZF h.1.aut k.1.aut
  refine ⟨H,⟨⟨aut,?_⟩,?_⟩,edges⟩
  · intro m p q pq
    obtain_dep ⟨s,ps,sq⟩ := (edges p q).mp pq
    exact (h.1.lengths m p s ps).trans (k.1.lengths m s q sq)
  · intro p q pq i hi s
    obtain_dep ⟨t,pt,tq⟩ := (edges p q).mp pq
    exact (h.2 p t pt i hi s).trans (k.2 t q tq i hi s)

/-- 任意实际尾坐标交换自动给出同一规范名字的固定证书。 -/
theoremₛ Rp_name_d.coordinate_swap_l {ω A P R r i κ a b n} (name product) (fa : M.IsSetFunction I A) (alphabet : Entry_d M i κ A)
    (pa : Pfn_d I ω κ a) (pb : Pfn_d I ω κ b) (outside : ¬ M.mem i n) :
    ∃ F, Fp_tail_d I n P R F ∧ Nmap_d M F r r ∧
      ∀ s t, Entry_d M s t F ↔ M.mem s P ∧ Fc_swap_d i a b s t := by
  obtain_dep ⟨F,aut,edges,_,tails⟩ := fp_coordinate_swap_l hZF fa alphabet pa pb product
  exact ⟨F,tails n outside,name.aut_fixed_l hZF product (tails n outside).1,edges⟩

/-- 从两条原乘积条件的实际尾坐标自动恢复交换参数，无需另给局部力迫实例。 -/
theoremₛ Rp_name_d.swap_l {ω A P R r i p q a b n} (name product) (hw : M.IsOmega ω) (fa hp) (hq : M.mem q P) (ip : Entry_d M i a p) (iq : Entry_d M i b q)
    (outside) : ∃ F, Fp_tail_d I n P R F ∧ Nmap_d M F r r ∧
      ∀ s t, Entry_d M s t F ↔ M.mem s P ∧ Fc_swap_d i a b s t := by
  obtain_dep ⟨m,_,fp⟩ := (product.conditions p).mp hp
  obtain_dep ⟨k,_,fq⟩ := (product.conditions q).mp hq
  obtain_dep ⟨κ,_,iκ,_,_⟩ := fp.coordinates i a ip
  exact name.coordinate_swap_l hZF product fa iκ
    (fp_coord_pfn_l hZF hw fa iκ fp ip) (fp_coord_pfn_l hZF hw fa iκ fq iq) outside

/-- 在指定固定域下的尾齐性把强迫条件精确约减为其基底条件。 -/
private theoremₛ rp_homogeneous_force_l {ω A P R n p a u k}
    (hw : M.IsOmega ω) (fa : M.IsSetFunction I A) (product : Fp_product_d hZF ω A P R)
    (φ : Formula u k) (closed : φ.FreeClosed) (ρ : Env M k)
    (names : ∀ i, Name_d M P (ρ.bound i))
    (hp : M.mem p P) (ha : M.mem a P) (pa : Entry_d M p a R)
    (agree : ∀ q, Below_d M P R P q a → Fp_agree_d hZF n p q)
    (transport : ∀ {F s}, Fp_tail_d I n P R F → Entry_d M p s F → ∀ i, Nmap_d M F (ρ.bound i) (ρ.bound i)) :
    Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ a := by
  have O := product.order_l hZF
  have regular := forces_closed_regular_l O hZF φ closed ρ names
  have nz {q} (hq : M.mem q P) : q ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) P (eq ▸ hq)
  refine ⟨fun forced => regular.2 a ha (nz ha) fun q hq => ?_,regular.1 a p ha ⟨hp,nz hp,pa⟩⟩
  obtain_dep ⟨F,s,tail,ps,v,vs,vq⟩ := fp_tail_homogeneous_l hZF hw fa product hp hq.1 (agree q hq)
  have transported := (aut_forces_closed_l hZF tail.1.aut φ closed ρ ρ names (transport tail ps) ps).mp forced
  exact ⟨v,⟨vs.1,vs.2.1,vq⟩,regular.1 s v (tail.1.aut.domain p s ps).2 vs transported⟩

theoremₛ Rp_name_d.tail_reduce_l {ω A P R r n C S b p a} (name hw fa product stage hn)
    {u k} (φ closed ρ params)
    (hp : M.mem p P) (ha : M.mem a C) (cut : M.IsRestrictionOf I a p n) :
    Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ a := by
  have sub : M.MemberSubset C P := fun q hq => ((stage.stage.product_read_l hZF product hn).1 q).mp hq |>.1
  have hP := rp_params_names_l hZF name product stage hn params
  exact rp_homogeneous_force_l hZF hw fa product φ closed ρ hP.1
    hp (sub a ha) ((product.order p a).mpr ⟨hp,sub a ha,fun i s is => ⟨s,((cut.2 i s).mp is).2,fun _ h => h⟩⟩)
    (fun q hq i hi s t is it j x y jx jy => by
      obtain_dep ⟨v,iv,sv⟩ := ((product.order q a).mp hq.2.2).2.2 i s ((cut.2 i s).mpr ⟨hi,is⟩)
      obtain_dep ⟨m,_,fq⟩ := (product.conditions q).mp hq.1
      obtain_dep ⟨_,_,_,_,ft⟩ := fq.coordinates i t it
      obtain_dep ⟨c,pair,hc⟩ := jx
      exact ft.1.2 j x y ⟨c,pair,fq.function.2 i v t iv it ▸ sv c hc⟩ jy)
    (fun tail _ => hP.2 tail)

/-- 真值的证据总可取自已固定的前缀滤子，尾部泛型不再参与判定。 -/
theoremₛ Rp_name_d.prefix_truth_l {ω A P R r n C S b W} (name hw) (fa : M.IsSetFunctionFromTo I A ω W) (product stage hn)
    {G} (generic : Generic_d M P R P G)
    {k} (φ : Formula 1 k) (closed : φ.FreeClosed) (ρ params)
    (η : Env (extension_l M hZF P R P G) k) (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    Formula.satisfies η φ ↔ ∃ a, M.mem a C ∧ G a ∧ Forces_d M P R P φ ρ a := by
  have O := product.order_l hZF
  have truth := forcing_closed_truth_l hZF O generic φ closed ρ η values
  refine ⟨fun h => ?_,fun ⟨a,_,ha,forced⟩ => truth.mp ⟨a,ha,forced⟩⟩
  obtain_dep ⟨p,hp,forced⟩ := truth.mpr h
  have small := product.project_generic_l hZF hw hn fa stage.stage generic
  obtain_dep ⟨a,ha,q,hq,qa⟩ := small.inhabited
  obtain_dep ⟨u,hu,up,uq⟩ := generic.directed p q hp hq
  obtain_dep ⟨m,hm,fu⟩ := (product.conditions u).mp (generic.proper u hu).1
  have ua := ((product.order u q).mp uq).2.2.trans_l I qa
  obtain_dep ⟨c,cut,fc⟩ := fu.restrict_l hZF (ua.domain_l I fu ((stage.stage.conditions a).mp ha))
  have hc := (stage.stage.conditions c).mpr fc
  have hcp := (product.conditions c).mpr ⟨n,hn,fc⟩
  have cg := generic.upward u c hu hcp ((product.order u c).mpr
    ⟨(generic.proper u hu).1,hcp,fun i s is => ⟨s,((cut.2 i s).mp is).2,fun _ h => h⟩⟩)
  have regular := forces_closed_regular_l O hZF φ closed ρ (rp_params_names_l hZF name product stage hn params).1
  have forceu := regular.1 p u (generic.proper p hp).1 ⟨(generic.proper u hu).1,(generic.proper u hu).2,up⟩ forced
  exact ⟨c,hc,cg,(name.tail_reduce_l hZF hw fa.1 product stage hn φ closed ρ params (generic.proper u hu).1 hc cut).mp forceu⟩

theoremₛ Fp_product_d.whom_l {ω A P R} (product hw) (fa : M.IsSetFunction I A) : Whom_d M P R P := by
  letₛ o := ⟪∅[M]⟫
  intro p q hp _ hq _
  obtain_dep ⟨F,s,tail,ps,cmp⟩ := fp_tail_homogeneous_l hZF hw fa product hp hq
    (show Fp_agree_d hZF o p q from fun i hi => (ho i hi).elim)
  exact ⟨F,s,tail.1.aut,ps,cmp⟩

theoremₛ Fp_product_d.empty_top_l {ω A P R o} (product hw) (empty : ∀ x, ¬ M.mem x o) : M.mem o P ∧ ∀ p, M.mem p P → Entry_d M p o R := by
  obtain_dep ⟨z,hz,hzω⟩ := hw.1.1
  have eq : z = o := hZF.1.eq_of_same_members z o (fun x => iff_of_false (hz x) (empty x))
  have seq := Structure.IsSequenceOfLength.empty I empty
  have ho := (product.conditions o).mpr ⟨o,eq ▸ hzω,seq.2.1,seq.2.2,fun _ _ ⟨v,_,hv⟩ => (empty v hv).elim⟩
  exact ⟨ho,fun p hp => (product.order p o).mpr ⟨hp,ho,fun _ _ ⟨v,_,hv⟩ => (empty v hv).elim⟩⟩

theoremₛ Fp_aut_d.empty_fixed_l {ω A P R o F} (product hw empty) (aut : Fp_aut_d I P R F) : Entry_d M o o F := by
  obtain_dep ⟨q,oq⟩ := aut.aut.total o (product.empty_top_l hZF hw empty).1
  have dom := (aut.lengths o o q oq).mp (Structure.IsSequenceOfLength.empty I empty).2.2
  obtain_dep ⟨_,_,fq⟩ := (product.conditions q).mp (aut.aut.domain o q oq).2
  have eq : q = o := hZF.1.eq_of_same_members q o (fun v => iff_of_false (by
    intro hv
    obtain_dep ⟨i,s,pair⟩ := fq.function.1 v hv
    exact empty i ((dom i).mpr ⟨s,⟨v,pair,hv⟩⟩)) (empty v))
  exact eq ▸ oq

/-- 允许规范实数并名字与任意有限地参数；不把实数并名字冒充检查名字。 -/
theoremₛ Rp_name_d.top_force_l {ω A P R r o} (name hw fa product empty)
    {a k} (φ : Formula a k) (closed : φ.FreeClosed) (ρ : Env M k)
    (params : ∀ i, ρ.bound i = r ∨ ∃ x, Check_d M o x (ρ.bound i)) :
    ∀ p, M.mem p P → (Forces_d M P R P φ ρ p ↔ Forces_d M P R P φ ρ o) := by
  obtain_dep ⟨ho,top⟩ := product.empty_top_l hZF hw empty
  exact fun p hp => rp_homogeneous_force_l hZF hw fa product φ closed ρ
    (fun i => (params i).elim (fun eq => eq.symm ▸ name.name) (fun ⟨_,check⟩ => check_name_l M (check_range_l M hZF) ho check))
    hp ho (top p hp) (fun _ _ i hi => (empty i hi).elim)
    (fun tail _ i => let fixed := tail.1.empty_fixed_l hZF product hw empty
      (params i).elim (fun eq => eq.symm ▸ name.aut_fixed_l hZF product tail.1)
        (fun ⟨_,check⟩ => aut_check_fixed_l hZF tail.1.aut fixed check))

theoremₛ Rp_name_d.top_decides_l {ω A P R r o} (name hw fa product empty) {a k} (φ closed ρ params) :
    Forces_d M P R P φ ρ o ∨ Forces_d M P R P (.neg φ) ρ o := by
  rcases Classical.em (Forces_d M P R P φ ρ o) with yes | no
  · exact Or.inl yes
  · exact Or.inr ((forces_neg_l hZF.1 φ ρ o).mpr (fun p hp forced =>
      no ((name.top_force_l hZF hw fa product empty φ closed ρ params p hp.1).mp forced)))

theoremₛ Rp_name_d.top_truth_l {ω A P R r o} (name hw fa product empty) {G} (generic : Generic_d M P R P G)
    {k} (φ : Formula 1 k) (closed : φ.FreeClosed) (ρ params)
    (η : Env (extension_l M hZF P R P G) k) (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    Forces_d M P R P φ ρ o ↔ Formula.satisfies η φ := by
  have truth := forcing_closed_truth_l hZF (product.order_l hZF) generic φ closed ρ η values
  constructor
  · intro forced
    obtain_dep ⟨p,hp⟩ := generic.inhabited
    exact truth.mp ⟨p,hp,(name.top_force_l hZF hw fa product empty φ closed ρ params p (generic.proper p hp).1).mpr forced⟩
  · intro valid
    obtain_dep ⟨p,hp,forced⟩ := truth.mpr valid
    exact (name.top_force_l hZF hw fa product empty φ closed ρ params p (generic.proper p hp).1).mp forced

end YesMetaZFC.Model.Forcing.Internal
