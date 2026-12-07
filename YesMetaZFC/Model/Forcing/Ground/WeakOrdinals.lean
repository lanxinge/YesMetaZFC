import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Ground.Graph
import YesMetaZFC.SetTheory.Collapse.MembershipRank

/-! # 弱传递地面解释名称不产生新序数 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u
variable {M : Structure.{u}}

/-- 名称的序数值严格小于地面中包含它的成员秩界。
    归纳沿有序对左坐标的成员路径进行，无须扩张满足收集。 -/
theorem weak_ordinal_val_old_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {Q t : M.Domain} {G : M.Domain → Prop} {x : SG_set.{u}}
    (val : Val_d M Q G t x) (ord : sg_structure.{u}.IsOrdinal x) :
    ∃ α, M.IsOrdinal α ∧ ground_map_l M wf α = x := by
  let V := sg_structure.{u}
  let i := ground_map_l M wf
  let H := ZF.modelsKP (ZFC.models_zf_l sg_project_zfc)
  have full := ground_map_full_l M wf
  have inj := ground_map_injective_l M wf K.1
  have old {α} (o : M.IsOrdinal α) : V.IsOrdinal (i α) :=
    image_ordinal_l (N := V) i inj full K.1 SG_set.foundation o
  have subset {a b : V.Domain} (oa : V.IsOrdinal a) (ob : V.IsOrdinal b) (s : V.MemberSubset a b) :
      a = b ∨ V.mem a b := by
    rcases oa.trichotomy H.1 ob (KP.difference_exists_d H) (KP.intersection_exists_d H a b) with e | ab | ba
    · exact .inl (H.1.eq_of_same_members a b e)
    · exact .inr ab
    · exact (KP.mem_irrefl_d H b (s b ba)).elim
  obtain_dep ⟨T,θ,F,tr,tT,oθ,fn,dec⟩ := kp_membership_rank_l K sep wf t
  have bound (s : M.Domain) (sT : M.mem s T) (β : M.Domain) (sβ : Rd_entry_d s β F)
      (y : V.Domain) (sy : Val_d M Q G s y) (oy : V.IsOrdinal y) : V.MemberSubset y (i β) := by
    induction s using wf.transGen.induction generalizing β y with
    | h s ih =>
      intro z zy
      obtain_dep ⟨r,p,rp,_,rz⟩ := (val_mem_l M sy).mp zy
      have rs := entry_descent_l M rp
      obtain_dep ⟨h,tag,hs⟩ := rp
      obtain_dep ⟨v,hv,rv⟩ := (kpair_union_l M tag r).mpr (Or.inl rfl)
      have rT := tr v (tr h (tr s sT h hs) v hv) r rv
      obtain_dep ⟨γ,γθ,rγ⟩ := fn.2.1 r rT
      have γβ : V.mem (i γ) (i β) := (image_member_l (N := V) i inj full).mpr (dec r s γ β rγ sβ rs)
      rcases subset (oy.mem zy) (old (oθ.mem γθ)) (ih r rs rT γ rγ z rz (oy.mem zy)) with eq | lt
      · exact eq.symm ▸ γβ
      · exact (old (oθ.mem (fn.bound_l sβ).2)).transitive (i γ) γβ z lt
  obtain_dep ⟨β,βθ,tβ⟩ := fn.2.1 t tT
  rcases subset ord (old (oθ.mem βθ)) (bound t tT β tβ x val ord) with eq | lt
  · exact ⟨β,oθ.mem βθ,eq.symm⟩
  · obtain_dep ⟨α,αβ,eq⟩ := (full β x).mp lt
    exact ⟨α,(oθ.mem βθ).mem αβ,eq⟩

/-- 在同一实际解释中，每个内部序数均为唯一旧序数的真值。 -/
theorem weak_no_new_ordinals_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) {Q : M.Domain} (empty : ∃ s, Name_d M Q s)
    (G : M.Domain → Prop) :
    let N := name_domain_l M wf (ground_setlike_l M) Q empty
    let E := ext_structure_l N G
    ∀ x : E.Domain, E.IsOrdinal x → ∃ α, M.IsOrdinal α ∧ ground_map_l M wf α = x.val := by
  intro N E x o
  let V := sg_structure.{u}
  let e : E.Domain → V.Domain := Subtype.val
  have full (a : E.Domain) (y : V.Domain) : V.mem y (e a) ↔ ∃ b, E.mem b a ∧ e b = y :=
    ⟨fun h => ⟨⟨y,ext_transitive_l N G a.property h⟩,h,rfl⟩,fun ⟨b,h,hb⟩ => hb ▸ h⟩
  have ord := image_ordinal_l e (fun _ _ h => Subtype.ext h) full
    (ext_extensional_l N G) SG_set.foundation o
  obtain ⟨t,val⟩ := (ext_iff_l M wf (ground_setlike_l M) Q empty G _).mp x.property
  exact weak_ordinal_val_old_l K sep wf val ord

end YesMetaZFC.Model.Forcing.Internal
