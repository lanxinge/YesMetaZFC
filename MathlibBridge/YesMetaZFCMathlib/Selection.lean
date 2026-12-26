import YesMetaZFC.SetTheory.Shallow.Selection
import YesMetaZFCMathlib.Reading
import Mathlib.Data.Set.Function

/-! # 从外部存在证明取得纤维条件，再在模型中实现见证 -/
namespace YesMetaZFC.SetTheory.Shallow
open Definitional.Project InnerModel
universe u uA uB
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
  {A B F G L S T : M.Domain} {f : Point.{u,uA} A → Point.{u,uB} B}
  {l s : Set (Point.{u,uA} A)} {t : Set (Point.{u,uB} B)}

theorem Maps.edge_l (v : Maps I F f) {x y} (hx : M.mem x A) (hy : M.mem y B) :
    M.PairMember I x y F ↔ f (pt hx) = pt hy := by
  rw [← v.value]
  exact Shallow.edge_l v.graph hx hy

private theorem left_l (v : Maps I F f) (g : M.IsSetFunctionFromTo I G B A)
    (r : ∀ x y, M.PairMember I x y F → M.PairMember I y x G) :
    Function.LeftInverse (act g) f := by
  intro p
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  obtain ⟨y,hy,e⟩ := v.graph.2.2 x hx
  rw [(v.edge_l hx hy).mp e]
  exact (edge_l g hy hx).mp (r x y e)

theorem left_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) :
    HasLeft_d (kp_pair_l k) F A B ↔ Function.HasLeftInverse f := by
  constructor
  · rintro ⟨G,g,r⟩
    exact ⟨_,left_l v g r⟩
  · rintro ⟨g,h⟩
    refine left_graph_l k v.graph (v.inj_l.mpr h.injective) ?_
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := pt_cases_l (g (pt hy))
    exact ⟨x,hx⟩

theorem inverse_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) :
    HasInverse_d (kp_pair_l k) F A B ↔ ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  constructor
  · rintro ⟨G,g,r⟩
    refine ⟨_,left_l v g (fun x y => (r x y).mpr),?_⟩
    rw [← v.value]
    exact left_l (map_l g) v.graph (fun y x => (r x y).mp)
  · rintro ⟨g,h,r⟩
    exact reverse_exists_l k v.graph (v.inj_l.mpr h.injective) (v.surj_l.mpr r.surjective)

/-- 这里只取外部见证在单个纤维中的一个点，无需将整个外部子集编码成模型元素。 -/
private theorem hit_l (v : Maps I F f) (q : Reads T t)
    (e : f '' s = t) (y) (hy : M.mem y T) :
    ∃ x, (∃ hx : M.mem x A, pt hx ∈ s) ∧ M.PairMember I x y F := by
  have b := q.sub y hy
  obtain ⟨p,hp,h⟩ := show pt b ∈ f '' s from e.symm ▸ (q.mem y b).mp hy
  obtain ⟨x,hx,rfl⟩ := pt_cases_l p
  exact ⟨x,⟨hx,hp⟩,(v.edge_l hx b).mpr h⟩

theorem covers_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) (r : Reads S s) (q : Reads T t) :
    Covers_d (kp_pair_l k) F S T ↔ ∃ u, u ⊆ s ∧ f '' u = t := by
  constructor
  · rintro ⟨U,h,e⟩
    have a := elements_l.{u,uA} (fun x hx => r.sub x (h x hx))
    exact ⟨_,(a.subset_l r).mp h,((Reads.image_l v a e).eq_l q k.1).mp rfl⟩
  · rintro ⟨u,h,e⟩
    apply covers_l k v.graph
    intro y hy
    obtain ⟨x,⟨hx,hp⟩,xy⟩ := hit_l v q e y hy
    exact ⟨x,(r.mem x hx).mpr (h hp),xy⟩

theorem image_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) (q : Reads T t) :
    Covers_d (kp_pair_l k) F A T ↔ ∃ u, f '' u = t := by
  simpa only [Set.subset_univ, true_and] using covers_iff_l k v (univ_l A) q

theorem submap_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) (r : Reads S s) (q : Reads T t) :
    Submap_d (kp_pair_l k) F S T ↔ ∃ g : s → t, ∀ x : s, f x = (g x : Point.{u,uB} B) := by
  constructor
  · rintro ⟨G,g,e⟩
    have m : Set.MapsTo f s t := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := pt_cases_l p
      obtain ⟨y,hy,xy⟩ := g.2.2 x ((r.mem x hx).mpr hp)
      exact (q.mem_l (v.at_l (at_l hx) (e x y xy))).mp hy
    exact ⟨fun x => ⟨_,m x.property⟩,fun _ => rfl⟩
  · rintro ⟨g,h⟩
    apply submap_l k v.graph r.sub
    intro x hx y xy
    have a := r.sub x hx
    apply (q.mem_l (v.at_l (at_l a) xy)).mpr
    rw [h ⟨_,(r.mem x a).mp hx⟩]
    exact (g _).property

theorem onto_submap_iff_l (k : M.Models KP) (v : Maps (kp_pair_l k) F f) (r : Reads S s) (q : Reads T t) :
    OntoSubmap_d (kp_pair_l k) F S T ↔
      ∃ (u : Set (Point.{u,uB} B)) (g : s → u), t ⊆ u ∧ Function.Surjective g ∧
        ∀ x : s, f x = (g x : Point.{u,uB} B) := by
  constructor
  · rintro ⟨U,sub,G,g,onto,e⟩
    have m : t ⊆ f '' s := by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := pt_cases_l p
      obtain ⟨x,hx,xy⟩ := onto y (sub y ((q.mem y hy).mpr hp))
      have a := r.sub x hx
      exact ⟨_,(r.mem x a).mp hx,(v.edge_l a hy).mp (e x y xy)⟩
    refine ⟨f '' s,fun x => ⟨f x,Set.mem_image_of_mem _ x.property⟩,m,?_,fun _ => rfl⟩
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨u,g,sub,onto,e⟩
    obtain ⟨U,h⟩ := image_exists_l k v.graph S
    have a := Reads.image_l v r h
    obtain ⟨G,b,l⟩ := submap_l k v.graph r.sub (T := U)
      fun x hx y xy => (h y).mpr ⟨x,hx,xy⟩
    refine ⟨U,(q.subset_l a).mpr ?_,G,b,?_,l⟩
    · intro y hy
      obtain ⟨x,hx⟩ := onto ⟨y,sub hy⟩
      exact ⟨x,x.property,(e x).trans (congrArg Subtype.val hx)⟩
    · intro y hy
      obtain ⟨x,hx,xy⟩ := (h y).mp hy
      obtain ⟨c,_,xc⟩ := b.2.2 x hx
      exact ⟨x,hx,v.graph.1.2 x c y (l x c xc) xy ▸ xc⟩

variable (z : M.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

theorem right_iff_l (v : Maps J F f) : HasRight_d J F A B ↔ Function.HasRightInverse f := by
  constructor
  · rintro ⟨G,g,r⟩
    rw [← v.value]
    exact ⟨act g,left_l (map_l g) v.graph r⟩
  · rintro ⟨g,h⟩
    exact right_graph_l z (v.surj_l.mpr h.surjective)

theorem extending_iff_l (v : Maps J F f) (b : Reads L l) (r : Reads S s) (q : Reads T t) :
    Extending_d J F L S T ↔ ∃ u, l ⊆ u ∧ u ⊆ s ∧ f '' u = t ∧ Set.InjOn f u := by
  constructor
  · rintro ⟨U,d,h,e,i⟩
    have a := elements_l.{u,uA} (fun x hx => r.sub x (h x hx))
    refine ⟨_,(b.subset_l a).mp d,(a.subset_l r).mp h,((Reads.image_l v a e).eq_l q z.1).mp rfl,?_⟩
    intro p hp w hw eq
    obtain ⟨x,hx,rfl⟩ := pt_cases_l p
    obtain ⟨y,hy,rfl⟩ := pt_cases_l w
    obtain ⟨c,hc,xc⟩ := v.graph.2.2 x hx
    exact (pt_eq_l hx hy).mpr (i x ((a.mem x hx).mpr hp) y ((a.mem y hy).mpr hw) c xc
      ((v.edge_l hy hc).mpr (eq.symm.trans ((v.edge_l hx hc).mp xc))))
  · rintro ⟨u,d,h,e,i⟩
    apply extending_l z v.graph
    · intro x hx
      have a := b.sub x hx
      obtain ⟨y,hy,xy⟩ := v.graph.2.2 x a
      refine ⟨y,(q.mem y hy).mpr ?_,xy⟩
      rw [← e]
      exact ⟨_,d ((b.mem x a).mp hx),(v.edge_l a hy).mp xy⟩
    · intro y hy
      obtain ⟨x,⟨hx,hp⟩,xy⟩ := hit_l v q e y hy
      refine ⟨x,(r.mem x hx).mpr (h hp),xy,fun w hw wy => ?_⟩
      have c := b.sub w hw
      exact (pt_eq_l c hx).mp (i (d ((b.mem w c).mp hw)) hp
        (((v.edge_l c (q.sub y hy)).mp wy).trans ((v.edge_l hx (q.sub y hy)).mp xy).symm))

theorem transversal_iff_l (v : Maps J F f) (r : Reads S s) (q : Reads T t) :
    Transversal_d J F S T ↔ ∃ u, u ⊆ s ∧ f '' u = t ∧ Set.InjOn f u := by
  obtain ⟨L,l⟩ := empty_exists_l (ZF.modelsKP (ZFC.models_zf_l z))
  have e : Transversal_d J F S T ↔ Extending_d J F L S T :=
    ⟨fun ⟨U,h⟩ => ⟨U,fun x hx => (l x hx).elim,h⟩,fun ⟨U,_,h⟩ => ⟨U,h⟩⟩
  simpa only [Set.empty_subset, true_and] using e.trans (extending_iff_l z v (empty_l A l) r q)

private theorem bij_image_l : f '' s = t ∧ Set.InjOn f s ↔ Set.BijOn f s t :=
  ⟨fun ⟨e,i⟩ => e ▸ i.bijOn_image,fun h => ⟨h.image_eq,h.injOn⟩⟩

theorem subset_bij_iff_l (v : Maps J F f) (r : Reads S s) (q : Reads T t) :
    Transversal_d J F S T ↔ ∃ u, u ⊆ s ∧ Set.BijOn f u t := by
  simpa only [bij_image_l] using transversal_iff_l z v r q

theorem subset_inj_iff_l (v : Maps J F f) (r : Reads S s) (q : Reads T t) :
    Transversal_d J F S T ↔ ∃ u, u ⊆ s ∧ Set.InjOn f u ∧ f '' u = t :=
  (transversal_iff_l z v r q).trans (exists_congr fun _ => and_congr_right fun _ => and_comm)

theorem image_inj_iff_l (v : Maps J F f) (q : Reads T t) :
    Transversal_d J F A T ↔ ∃ u, f '' u = t ∧ Set.InjOn f u := by
  simpa only [Set.subset_univ, true_and] using transversal_iff_l z v (univ_l A) q

theorem extend_bij_iff_l (v : Maps J F f) (b : Reads L l) (r : Reads S s) (q : Reads T t) :
    Extending_d J F L S T ↔ ∃ u, l ⊆ u ∧ u ⊆ s ∧ Set.BijOn f u t := by
  simpa only [bij_image_l] using extending_iff_l z v b r q

theorem extend_univ_iff_l (v : Maps J F f) (b : Reads L l) (q : Reads T t) :
    Extending_d J F L A T ↔ ∃ u, l ⊆ u ∧ Set.BijOn f u t := by
  simpa only [Set.subset_univ, true_and] using extend_bij_iff_l z v b (univ_l A) q

end YesMetaZFC.SetTheory.Shallow
