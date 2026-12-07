import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Closure.FiniteDecode

section _merged_0_ArchiveCut
/-! # 严格前段的四张限制表及共同量词界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 新量词界只收集早期模型码、成员模型载体及其成员、关系、旧腿与滤子。 -/
set_predicate Cl_restrict_bound0_d / cl_restrict_bound0_m (β B T N G H x) in M using (Extensional M) :=
  ⟪(∃ i ∈ β, ∃ c ∈ B, ∃ A ∈ B, ∃ R ∈ B, rd_entry0_sat_l(i,c,N) ∧ Co_member0_d(c,A,R) ∧
      (Formula.satisfies_extensionalEq_iff_eq(x,c) ∨ Formula.satisfies_extensionalEq_iff_eq(x,A) ∨
        Formula.satisfies_extensionalEq_iff_eq(x,R) ∨ x ∈ A)) ∨
    (∃ p ∈ T, rd_entry0_sat_l(p,x,G)) ∨ (∃ i ∈ β, rd_entry0_sat_l(i,x,H))⟫

theorem cl_restrict_bound0_delta_l {n} (β B T N G H x : Term n) :
    (cl_restrict_bound0_m β B T N G H x).IsDelta0 := by
  refine .disj ?_ (.disj (.existsMem _ (rd_entry0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..)))
  iterate 4 apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) (.conj (co_member0_delta_l ..)
    (.disj (.atom ..) (.disj (.atom ..) (.disj (.atom ..) (.mem ..)))))

/-- 原实际四张表的限制和较小的共同量词界。 -/
structure Cl_archive_cut_d (β B T N G H b t n g h : M.Domain) : Prop where
  order : Res0_d t T β β
  model : Res0_d n N β B
  arrows : Res0_d g G t B
  filters : Res0_d h H β B
  bound : ∀ x, M.mem x b ↔ M.mem x B ∧ Cl_restrict_bound0_d β B t N G H x
  model_read : ∀ i c, Rd_entry_d i c n ↔ M.mem i β ∧ Rd_entry_d i c N
  arrow_read : ∀ i j f, It_map0_d g i j f ↔ M.mem j β ∧ It_map0_d G i j f
  filter_read : ∀ i U, Rd_entry_d i U h ↔ M.mem i β ∧ Rd_entry_d i U H

/-- 限制操作保留原图的实际取值。 -/
theorem cl_restrict_entry_l {F A B r i x : M.Domain} (cut : Res0_d r F A B) :
    Rd_entry_d i x r ↔ M.mem i A ∧ M.mem x B ∧ Rd_entry_d i x F := by
  constructor
  · rintro ⟨p,tag,pr⟩
    obtain_dep ⟨a,ha,b,hb,ab⟩ := cut.2.1 p pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag ab
    exact ⟨ha,hb,p,tag,cut.1 p pr⟩
  · rintro ⟨ha,hb,ix⟩
    exact (cut.2.2 i ha x hb).mpr ix

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ArchiveCut

section _merged_1_ArchiveScope
/-! # 搬运档案的严格前段各载体、坐标图和滤子共用同一坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 从原模型表读取档案检查中使用的同一载体及关系图。 -/
theorem cl_archive_chart_l (K : M.Models KP) {B α T N G H z κ J i c X R : M.Domain}
    (h : Co_history_eval0_d B α T N G H z κ J)
    (ic : Rd_entry_d i c N) (chart : Co_member0_d c X R) :
    M.mem i α ∧ M.mem c B ∧ M.mem X B ∧ M.mem R B ∧ M.MemberSubset X B := by
  have ⟨ia,cb⟩ := h.1.2.1.bound_l ic
  obtain_dep ⟨Y,yb,S,sb,model,sub⟩ := h.2.1 i ia c cb ic
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M
    ((co_member0_iff_l K).mp chart).2.1.1 ((co_member0_iff_l K).mp model).2.1.1
  exact ⟨ia,cb,yb,sb,sub⟩

/-- 过渡图的函数性和原子检验使用实际模型表中的同一对行。 -/
theorem cl_archive_arrow_l (K : M.Models KP) {B α T N G H z κ J i j c X R d Y S f : M.Domain}
    (h : Co_history_eval0_d B α T N G H z κ J)
    (ic : Rd_entry_d i c N) (src : Co_member0_d c X R)
    (jd : Rd_entry_d j d N) (dst : Co_member0_d d Y S)
    (leg : It_map0_d G i j f) :
    Fn0_d X Y f ∧ ∀ x, M.mem x X → ∀ x', M.mem x' X → ∀ y, M.mem y Y → ∀ y', M.mem y' Y →
      Rd_entry_d x y f → Rd_entry_d x' y' f → (x = x' ↔ y = y') ∧ (M.mem x x' ↔ M.mem y y') := by
  obtain_dep ⟨ia,cb,xb,rb,_⟩ := cl_archive_chart_l K h ic src
  obtain_dep ⟨ja,db,yb,sb,_⟩ := cl_archive_chart_l K h jd dst
  obtain_dep ⟨p,_,pf⟩ := it_map0_iff_l.mp leg
  have fb := (h.1.2.2.1.bound_l pf).2
  exact h.2.2.1 i ia j ja c cb X xb R rb d db Y yb S sb f fb ic src jd dst leg

/-- 原检查的复合律适用于实际箭头上的全部取值，包括落在末行的值。 -/
theorem cl_archive_comp_l (K : M.Models KP)
    {B α T N G H z κ J i j k c X R d Y S b V U f g h x y v : M.Domain}
    (cert : Co_history_eval0_d B α T N G H z κ J)
    (ic : Rd_entry_d i c N) (src : Co_member0_d c X R)
    (jd : Rd_entry_d j d N) (mid : Co_member0_d d Y S)
    (kb : Rd_entry_d k b N) (dst : Co_member0_d b V U)
    (ij : It_map0_d G i j f) (jk : It_map0_d G j k g) (ik : It_map0_d G i k h)
    (xy : Rd_entry_d x y f) (yv : Rd_entry_d y v g) : Rd_entry_d x v h := by
  obtain_dep ⟨ia,_,_,_,sx⟩ := cl_archive_chart_l K cert ic src
  obtain_dep ⟨ja,_,_,_,sy⟩ := cl_archive_chart_l K cert jd mid
  obtain_dep ⟨ka,_,_,_,sv⟩ := cl_archive_chart_l K cert kb dst
  have bound {i j f} (m : It_map0_d G i j f) : M.mem f B := by
    obtain_dep ⟨p,_,pf⟩ := it_map0_iff_l.mp m
    exact (cert.1.2.2.1.bound_l pf).2
  have bf := (cl_archive_arrow_l K cert ic src jd mid ij).1.bound_l xy
  have bg := (cl_archive_arrow_l K cert jd mid kb dst jk).1.bound_l yv
  exact cert.1.2.2.2.2.2 i ia j ja k ka f (bound ij) g (bound jk) h (bound ik) ij jk ik
    x (sx x bf.1) y (sy y bf.2) v (sv v bg.2) xy yv

/-- 从原线性序和原函数表取得每一对有序阶段的实际箭头。 -/
theorem cl_archive_leg_l (K : M.Models KP) {B α T N G H z κ J i j : M.Domain}
    (cert : Co_history_eval0_d B α T N G H z κ J)
    (hj : M.mem j α) (ij : i = j ∨ M.mem i j) : ∃ f, It_map0_d G i j f := by
  obtain_dep ⟨order,linear⟩ := (il_linear0_iff_l K.1).mp cert.1.1
  have ij : Rd_entry_d i j T := ij.elim (fun h => h.symm ▸ order.refl j hj) (linear i j hj)
  obtain_dep ⟨p,pij,pT⟩ := ij
  obtain_dep ⟨f,_,pf⟩ := cert.1.2.2.1.2.1 p pT
  exact ⟨f,it_map0_iff_l.mpr ⟨p,pij,pf⟩⟩

/-- 同一对阶段在原箭头表中只有一张实际函数图。 -/
theorem cl_archive_leg_unique_l (K : M.Models KP) {B α T N G H z κ J i j f g : M.Domain}
    (cert : Co_history_eval0_d B α T N G H z κ J)
    (hf : It_map0_d G i j f) (hg : It_map0_d G i j g) : f = g := by
  obtain_dep ⟨p,tag,pf⟩ := it_map0_iff_l.mp hf
  obtain_dep ⟨q,tag',qg⟩ := it_map0_iff_l.mp hg
  exact (fn0_function_l K cert.1.2.2.1).1.2 p f g pf (kpair_unique_l M K.1 tag' tag ▸ qg)

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 严格早期各行、原箭头、滤子和限制后的四张整表共用同一实际成员域。 -/
structure Cl_prefix_scope_d {W R B : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain) (D Y e : M.Domain) : Prop where
  initial : Cl_initial_d D W R
  iso : Wc_iso_d D R Y e
  critical : M.MemberSubset B D
  height_mem : M.mem (w 10).val D
  length_mem : M.mem (w 1).val D
  chart : ∀ i c A S, (smdl_structure_l I (R := R) ne).mem i (w 10) →
    Rd_entry_d i c (w 3) → Co_member0_d c A S → M.mem c.val D ∧ M.mem A.val D ∧ M.mem S.val D
  arrow : ∀ i j c A S d B₀ T f, (smdl_structure_l I (R := R) ne).mem i (w 10) →
    (smdl_structure_l I (R := R) ne).mem j (w 10) → Rd_entry_d i c (w 3) → Co_member0_d c A S →
      Rd_entry_d j d (w 3) → Co_member0_d d B₀ T → It_map0_d (w 4) i j f → M.mem f.val D
  subset : ∀ i c A S x, (smdl_structure_l I (R := R) ne).mem i (w 10) →
    Rd_entry_d i c (w 3) → Co_member0_d c A S → (smdl_structure_l I (R := R) ne).MemberSubset x A → M.mem x.val D
  tables : ∀ b t n g h, Cl_archive_cut_d (w 10) (w 0) (w 2) (w 3) (w 4) (w 5) b t n g h →
    M.mem b.val D ∧ M.mem t.val D ∧ M.mem n.val D ∧ M.mem g.val D ∧ M.mem h.val D

/-- 从严格早期行的计数和有限编码深度直接构造档案前段的坍塌。 -/
theorem cl_prefix_scope_l {W R B H H₀ ε : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain)
    (kp : (smdl_structure_l I (R := R) ne).Models KP)
    (ω : (smdl_structure_l I (R := R) ne).Domain) (core : Cl_hc_core_d Z ne ω H H₀ ε)
    (checked : Co_strength_check0_d w) (count : Co_history_counted0_d (w 0) (w 3) ω (w 10))
    (ib : Cl_initial_d B W R) (wb : Wf_rel_d B R)
    (below : ∀ x : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem x (w 10) ↔ M.mem x.val B) :
    ∃ D Y e, Cl_prefix_scope_d Z (B := B) ne w D Y e := by
  let N := smdl_structure_l I (R := R) ne
  obtain_dep ⟨A,D,Y,e,union,base,read,init,iso⟩ :=
    cl_support_collapse_l Z ne kp.1 core.initial ib (core.iso.well_founded_l K) wb 8
  have members {i c X S : N.Domain} (hi : N.mem i (w 10)) (ic : Rd_entry_d i c (w 3))
      (chart : Co_member0_d c X S) : ∀ x : N.Domain, N.mem x X → M.mem x.val A := by
    obtain_dep ⟨tr,sm⟩ := (co_member0_iff_l kp).mp chart
    obtain_dep ⟨f,hf⟩ := count.read_l kp checked.1.1.2.1 hi ic sm.1.1
    exact fun x hx => (union x.val).mpr (.inl ((core.read x.val).mpr ⟨x.property,X,hx,tr,f,hf⟩))
  have subset {X x : N.Domain} (h : ∀ a : N.Domain, N.mem a X → M.mem a.val A)
      (sub : N.MemberSubset x X) : Cl_support_d W R A 1 x.val :=
    ⟨x.property,fun a aw ax => h ⟨a,aw⟩ (sub ⟨a,aw⟩ ax)⟩
  have graph {f : N.Domain} {n : Nat} (h : ∀ p, N.mem p f →
      ∃ x y : N.Domain, Cl_support_d W R A n x.val ∧ Cl_support_d W R A n y.val ∧ KPair_d N p x y) :
      Cl_support_d W R A (n+3) f.val := by
    refine ⟨f.property,fun p pw pf => ?_⟩
    obtain_dep ⟨x,y,hx,hy,hp⟩ := h ⟨p,pw⟩ pf
    exact cl_support_pair_l Z ne hp hx hy
  have charts {i c X S : N.Domain} (hi : N.mem i (w 10)) (ic : Rd_entry_d i c (w 3))
      (ch : Co_member0_d c X S) :
      Cl_support_d W R A 5 c.val ∧ Cl_support_d W R A 1 X.val ∧ Cl_support_d W R A 3 S.val := by
    have hx := members hi ic ch
    have sx := subset hx (fun _ h => h)
    have sr := graph (f := S) (n := 0) (fun p hp => by
      obtain_dep ⟨x,xx,y,yx,tag⟩ := ch.1.2.2 p hp
      exact ⟨x,y,hx x xx,hx y yx,tag⟩)
    exact ⟨cl_support_pair_l Z ne (n := 3) ch.1.1 (cl_support_mono_l base (by decide) sx) sr,sx,sr⟩
  have arrows {i j c X S d Y T f : N.Domain} (hi : N.mem i (w 10)) (hj : N.mem j (w 10))
      (ic : Rd_entry_d i c (w 3)) (ch : Co_member0_d c X S)
      (jd : Rd_entry_d j d (w 3)) (ct : Co_member0_d d Y T) (leg : It_map0_d (w 4) i j f) :
      Cl_support_d W R A 3 f.val := by
    have hx := members hi ic ch
    have hy := members hj jd ct
    have fn := (cl_archive_arrow_l kp checked.1 ic ch jd ct leg).1
    exact graph (n := 0) (fun p pf => by
      obtain_dep ⟨x,xx,y,yy,tag⟩ := fn.1 p pf
      exact ⟨x,y,hx x xx,hy y yy,tag⟩)
  have early {i : N.Domain} (hi : N.mem i (w 10)) : Cl_support_d W R A 0 i.val :=
    (union i.val).mpr (.inr ((below i).mp hi))
  have chart {i c : N.Domain} (hi : N.mem i (w 10)) (ic : Rd_entry_d i c (w 3)) :
      ∃ X S, Co_member0_d c X S := by
    obtain_dep ⟨X,_,S,_,ch,_⟩ := checked.1.2.1 i ((checked.2.1 i).mpr (.inl hi))
      c (checked.1.1.2.1.bound_l ic).2 ic
    exact ⟨X,S,ch⟩
  have any_arrow {i j f : N.Domain} (hi : N.mem i (w 10)) (hj : N.mem j (w 10)) (leg : It_map0_d (w 4) i j f) :
      Cl_support_d W R A 3 f.val := by
    obtain_dep ⟨c,_,ic⟩ := checked.1.1.2.1.2.1 i ((checked.2.1 i).mpr (.inl hi))
    obtain_dep ⟨d,_,jd⟩ := checked.1.1.2.1.2.1 j ((checked.2.1 j).mpr (.inl hj))
    obtain_dep ⟨X,S,ch⟩ := chart hi ic
    obtain_dep ⟨Y,T,ct⟩ := chart hj jd
    exact arrows hi hj ic ch jd ct leg
  have filter {i U : N.Domain} (hi : N.mem i (w 10)) (iu : Rd_entry_d i U (w 5)) :
      Cl_support_d W R A 1 U.val := by
    have hs := checked.1.2.2.2.1
    obtain_dep ⟨k,sk⟩ := (hs.index_l iu).2
    have iα := (checked.2.1 i).mpr (.inl hi)
    have kβ := (checked.1.1.1.1.mem ((checked.2.1 (w 10)).mpr (.inr (fun _ => Iff.rfl)))).transitive i hi
      k sk.predecessor_mem
    obtain_dep ⟨c,_,X,_,S,_,d,_,Y,_,T,_,p,_,f,_,a,_,J,_,V,_,kc,cm,_,_,_,_,_,_,iv,
      ⟨q,_,gen⟩,_⟩ := checked.1.2.2.2.2.1 i iα k sk.predecessor_mem sk
    have eq := (hs.function_l kp).2 i V U iv iu
    exact eq ▸ subset (members kβ kc cm) gen.2.1
  have h10 : Cl_support_d W R A 1 (w 10).val :=
    ⟨(w 10).property,fun t tw t10 => (union t).mpr (.inr ((below ⟨t,tw⟩).mp t10))⟩
  have h1 : Cl_support_d W R A 2 (w 1).val := by
    refine ⟨(w 1).property,fun t tw t1 => ?_⟩
    rcases (checked.2.1 ⟨t,tw⟩).mp t1 with h | eq
    · exact cl_support_step_l base (n := 0) ((union t).mpr (.inr ((below ⟨t,tw⟩).mp h)))
    · have et : t = (w 10).val := congrArg (fun x : N.Domain => x.val) (kp.1.eq_of_same_members _ _ eq)
      exact et.symm ▸ h10
  refine_pack ⟨D,Y,e,init,iso,fun x xb => (read x).mpr (cl_support_mono_l base (m := 0) (by decide)
    ((union x).mpr (.inr xb))),
    (read _).mpr (cl_support_mono_l base (by decide) h10),
    (read _).mpr (cl_support_mono_l base (by decide) h1),?_,?_,?_,?_⟩
  · intro i c X S hi ic ch
    obtain_dep ⟨hc,sx,sr⟩ := charts hi ic ch
    exact ⟨(read c.val).mpr (cl_support_mono_l base (by decide) hc),(read X.val).mpr (cl_support_mono_l base (by decide) sx),
      (read S.val).mpr (cl_support_mono_l base (by decide) sr)⟩
  · intro i j c X S d Y T f hi hj ic ch jd ct leg
    exact (read f.val).mpr (cl_support_mono_l base (by decide) (arrows hi hj ic ch jd ct leg))
  · intro i c X S x hi ic ch hx
    exact (read x.val).mpr (cl_support_mono_l base (by decide) (subset (members hi ic ch) hx))
  · intro b t n g h cut
    have t_key {p : N.Domain} (pt : N.mem p t) : ∃ i j : N.Domain,
        N.mem i (w 10) ∧ N.mem j (w 10) ∧ KPair_d N p i j := by
      obtain_dep ⟨i,hi,j,hj,tag⟩ := cut.order.2.1 p pt
      exact ⟨i,j,hi,hj,tag⟩
    have g_value {p f : N.Domain} (pt : N.mem p t) (pf : Rd_entry_d p f (w 4)) :
        Cl_support_d W R A 2 p.val ∧ Cl_support_d W R A 3 f.val := by
      obtain_dep ⟨i,j,hi,hj,tag⟩ := t_key pt
      exact ⟨cl_support_pair_l Z ne (n := 0) tag (early hi) (early hj),
        any_arrow hi hj (it_map0_iff_l.mpr ⟨p,tag,pf⟩)⟩
    have bs : Cl_support_d W R A 6 b.val := by
      refine ⟨b.property,fun x xw xb => ?_⟩
      rcases ((cut.bound ⟨x,xw⟩).mp xb).2 with chart | ⟨p,pt,pf⟩ | ⟨i,hi,iu⟩
      · obtain_dep ⟨i,hi,c,_,X,_,S,_,ic,ch,cases⟩ := chart
        obtain_dep ⟨cs,xs,rs⟩ := charts hi ic ch
        rcases cases with eq | eq | eq | hx
        · have ex : x = c.val := congrArg (fun z : N.Domain => z.val) eq
          exact ex.symm ▸ cs
        · have ex : x = X.val := congrArg (fun z : N.Domain => z.val) eq
          exact ex.symm ▸ cl_support_mono_l base (by decide) xs
        · have ex : x = S.val := congrArg (fun z : N.Domain => z.val) eq
          exact ex.symm ▸ cl_support_mono_l base (by decide) rs
        · exact cl_support_mono_l base (m := 0) (by decide) (members hi ic ch ⟨x,xw⟩ hx)
      · exact cl_support_mono_l base (by decide) (g_value pt pf).2
      · exact cl_support_mono_l base (by decide) (filter hi iu)
    have ts := graph (f := t) (n := 0) (fun p pt => by
      obtain_dep ⟨i,j,hi,hj,tag⟩ := t_key pt
      exact ⟨i,j,early hi,early hj,tag⟩)
    have ns := graph (f := n) (n := 5) (fun p pn => by
      obtain_dep ⟨i,hi,c,_,tag⟩ := cut.model.2.1 p pn
      have ic : Rd_entry_d i c (w 3) := ⟨p,tag,cut.model.1 p pn⟩
      obtain_dep ⟨X,S,ch⟩ := chart hi ic
      exact ⟨i,c,cl_support_mono_l base (by decide) (early hi),(charts hi ic ch).1,tag⟩)
    have gs := graph (f := g) (n := 3) (fun r rg => by
      obtain_dep ⟨p,pt,f,_,tag⟩ := cut.arrows.2.1 r rg
      obtain_dep ⟨ps,fs⟩ := g_value pt ⟨r,tag,cut.arrows.1 r rg⟩
      exact ⟨p,f,cl_support_step_l base ps,fs,tag⟩)
    have hs := graph (f := h) (n := 1) (fun p ph => by
      obtain_dep ⟨i,hi,U,_,tag⟩ := cut.filters.2.1 p ph
      exact ⟨i,U,cl_support_step_l base (early hi),filter hi ⟨p,tag,cut.filters.1 p ph⟩,tag⟩)
    exact ⟨(read b.val).mpr (cl_support_mono_l base (by decide) bs),
      (read t.val).mpr (cl_support_mono_l base (by decide) ts),(read n.val).mpr ns,
      (read g.val).mpr (cl_support_mono_l base (by decide) gs),(read h.val).mpr (cl_support_mono_l base (by decide) hs)⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ArchiveScope
