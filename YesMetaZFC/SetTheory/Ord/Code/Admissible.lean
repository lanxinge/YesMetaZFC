import YesMetaZFC.SetTheory.Ord.Code.SquareCertificate
import YesMetaZFC.SetTheory.Collapse.RelationIso
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! # 传递弱模型中的典范序数配对方块 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {L : Structure.{v}}

/-- KP 加分离中的集合良序有实际的序数坍塌和双射图。 -/
theorem wc_wellorder_l (K : L.Models KP) (sep : Sep_schema_d L) {X R : L.Domain}
    (o : L.IsSetCodedWellOrder (kp_pair_l K) R X) :
    ∃ A F, L.IsOrdinal A ∧ L.IsSetBijectionFromTo (kp_pair_l K) F X A ∧
      ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b R ↔ L.mem x y) := by
  have wf : Wf_rel_d X R := by
    intro Y yX ne
    obtain_dep ⟨a,aY,h⟩ := o.least Y yX ne
    refine ⟨a,aY,fun b bY ba => ?_⟩
    rcases h b bY with eq | ab
    · exact o.linear.2.1.1 a (yX a aY) ((K.1.eq_of_same_members a b eq).symm ▸ ba)
    · exact o.linear.2.1.1 a (yX a aY) (o.linear.2.1.2 a (yX a aY) b (yX b bY) a (yX a aY) ab ba)
  have ext : Wc_ext_d X R := by
    intro a aX b bX h
    rcases o.linear.2.2 a aX b bX with eq | ab | ba
    · exact K.1.eq_of_same_members a b eq
    · exact (o.linear.2.1.1 a aX ((h a aX).mpr ab)).elim
    · exact (o.linear.2.1.1 b bX ((h b bX).mp ba)).elim
  obtain_dep ⟨A,F,tr,_,f,read⟩ := wc_iso_l K sep wf ext
  have trans x (xA : L.mem x A) y (yA : L.mem y A) z (zA : L.mem z A)
      (xy : L.mem x y) (yz : L.mem y z) : L.mem x z := by
    obtain_dep ⟨a,aX,ax⟩ := f.2 x xA
    obtain_dep ⟨b,bX,by'⟩ := f.2 y yA
    obtain_dep ⟨c,cX,cz⟩ := f.2 z zA
    exact (read a c x z ax cz).mp (o.linear.2.1.2 a aX b bX c cX
      ((read a b x y ax by').mpr xy) ((read b c y z by' cz).mpr yz))
  have cmp x (xA : L.mem x A) y (yA : L.mem y A) :
      L.SameMembers x y ∨ L.mem x y ∨ L.mem y x := by
    obtain_dep ⟨a,aX,ax⟩ := f.2 x xA
    obtain_dep ⟨b,bX,by'⟩ := f.2 y yA
    rcases o.linear.2.2 a aX b bX with eq | ab | ba
    · have e := K.1.eq_of_same_members a b eq
      have eq' := f.1.1.1.2 a x y ax (e.symm ▸ by')
      exact .inl (fun _ => eq' ▸ Iff.rfl)
    · exact .inr (.inl ((read a b x y ax by').mp ab))
    · exact .inr (.inr ((read b a y x by' ax).mp ba))
  refine ⟨A,F,⟨tr,⟨⟨fun x _ => KP.mem_irrefl_d K x,trans,cmp⟩,?_⟩⟩,f,read⟩
  intro B BA ne
  obtain_dep ⟨x,xB,min⟩ := KP.mem_minimal_exists_d K ne
  exact ⟨x,xB,fun y yB => (cmp x (BA x xB) y (BA y yB)).elim Or.inl
    (fun h => h.elim Or.inr (fun yx => (min y yB yx).elim))⟩

/-- 方块和坍塌都在弱模型中构造。背景只用于确定有界配对比较是良序。 -/
theorem oc_admissible_square_l (Z : M.Models ZF) (K : L.Models KP) (sep : Sep_schema_d L)
    (e : L.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a v, M.mem v (e a) ↔ ∃ b, L.mem b a ∧ e b = v)
    {t : L.Domain} (ot : L.IsOrdinal t) :
    ∃ X η F, Oc_square_d t X η F ∧ L.IsSetBijectionFromTo (kp_pair_l K) F X η := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨X,pr⟩ := KP.kprod_exists_l K t t
  have g := (oc_grid_read_l K.1 (KP.exists_pair K)).mpr pr
  let ρ : Env L 1 := ⟨fun _ => t,fun _ => t⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ oc_less_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ oc_less_delta_l .. }
  obtain ⟨R,rel⟩ := rw_rel_exists_l K φ ρ X
  let τ : Env L 2 := ⟨fun i => [t,X].get i,fun _ => t⟩
  have g' := (oc_grid_sat_l (hE := k.1) (image_env_l e τ) (.bound 0) (.bound 1)).mp
    ((delta0_image_l e ei ef (oc_grid_delta_l ..) τ).mp ((oc_grid_sat_l (hE := K.1) τ ..).mpr g))
  have pr' := (oc_grid_read_l k.1 (KP.exists_pair k)).mp g'
  have ot' := image_ordinal_l e ei ef K.1 (fun _ => KP.mem_minimal_exists_d k) ot
  obtain_dep ⟨R',spec,wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z I ot' pr'
  have mem {x A} := @image_member_l L M e ei ef x A
  have read a b (aX : L.mem a X) (bX : L.mem b X) :
      Rd_entry_d a b R ↔ Rd_entry_d (e a) (e b) R' := by
    have move := delta0_image_l e ei ef φ.delta0 ((ρ.push a).push b)
    rw [image_env_push_l,image_env_push_l] at move
    have l : φ.toBinarySchema.denote ρ a b ↔ Oc_less_d (e t) (e a) (e b) :=
      move.trans (oc_less_sat_l (hE := k.1) (((image_env_l e ρ).push (e a)).push (e b))
        (.bound 2) (.bound 1) .newest)
    exact (rel.entry_l K).trans ((and_iff_right aX).trans ((and_iff_right bX).trans
      (l.trans ((oc_less_read_l k.1 (KP.exists_pair k) g' (mem.mpr aX) (mem.mpr bX)).trans
        (((spec.2.2 (e a) (e b)).trans ((and_iff_right (mem.mpr aX)).trans
          (and_iff_right (mem.mpr bX)))).symm)))))
  have w : L.IsSetCodedWellOrder (kp_pair_l K) R X := by
    refine ⟨⟨?_,⟨fun a aX ar => wo.linear.2.1.1 (e a) (mem.mpr aX) ((read a a aX aX).mp ar),?_⟩,?_⟩,?_⟩
    · intro p pR
      obtain_dep ⟨a,_,b,_,tag,_⟩ := (rel p).mp pR
      exact ⟨a,b,tag⟩
    · intro a aX b bX c cX ab bc
      exact (read a c aX cX).mpr (wo.linear.2.1.2 (e a) (mem.mpr aX) (e b) (mem.mpr bX) (e c) (mem.mpr cX)
        ((read a b aX bX).mp ab) ((read b c bX cX).mp bc))
    · intro a aX b bX
      rcases wo.linear.2.2 (e a) (mem.mpr aX) (e b) (mem.mpr bX) with eq | ab | ba
      · have h := ei (k.1.eq_of_same_members (e a) (e b) eq)
        exact .inl (fun _ => h ▸ Iff.rfl)
      · exact .inr (.inl ((read a b aX bX).mpr ab))
      · exact .inr (.inr ((read b a bX aX).mpr ba))
    · intro A AX ⟨a,aA⟩
      have sub v (vA : M.mem v (e A)) : M.mem v (e X) := by
        obtain ⟨x,xA,rfl⟩ := (ef A v).mp vA
        exact mem.mpr (AX x xA)
      obtain_dep ⟨v,vA,min⟩ := wo.least (e A) sub ⟨e a,mem.mpr aA⟩
      obtain ⟨x,xA,rfl⟩ := (ef A v).mp vA
      exact ⟨x,xA,fun b bA => (min (e b) (mem.mpr bA)).imp
        (fun h _ => ei (k.1.eq_of_same_members (e x) (e b) h) ▸ Iff.rfl) (fun h =>
          (read x b (AX x xA) (AX b bA)).mpr h)⟩
  obtain_dep ⟨η,F,o,fn,lt⟩ := wc_wellorder_l K sep w
  refine ⟨X,η,F,⟨ot,g,o,fn0_of_function_l K fn.1.1,fn.2,?_⟩,fn⟩
  intro a aX b bX x _ y _ ax by'
  exact ((oc_less_sat_l (hE := K.1) ((ρ.push a).push b) (.bound 2) (.bound 1) .newest).symm.trans
    (((rel.entry_l K).trans ((and_iff_right aX).trans (and_iff_right bX))).symm)).trans (lt a b x y ax by')

end YesMetaZFC.SetTheory
