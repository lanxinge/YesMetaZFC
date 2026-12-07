import YesMetaZFC.SetTheory.Ideal.WeakWellFounded
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.SetTheory.Internal.RealTrace
import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 弱名称扩张的实际集合呈示 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal Model.SmallGraph Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 包含传递地面与接受集的背景模型能求出全部地面名字的实际值。
    名字域由地面相对化公式分离，递归图逐点读回外部弱扩张。 -/
theorem il_weak_extension_code_l {c N R H : M.Domain} (ground : Smem_d I c N R)
    (trans : M.TransitiveSet N) (wf : _root_.WellFounded M.mem)
    (kN : (smdl_structure_l I (R := R) ground.1.2.1).Models KP)
    (Q : (smdl_structure_l I (R := R) ground.1.2.1).Domain) :
    let L := smdl_structure_l I (R := R) ground.1.2.1
    let wL : _root_.WellFounded L.mem := Subrelation.wf
      (fun h => (smem_member_l I ground.1 ground.2 _ _).mp h) (InvImage.wf Subtype.val wf)
    let E := ext_structure_l (il_weak_names_l kN wL Q) (fun p => M.mem p.val H)
    ∃ D A B, ∃ j : E.Domain → M.Domain, M.TransitiveSet D ∧ Function.Injective j ∧
      (∀ x y, M.mem y (j x) ↔ ∃ z, E.mem z x ∧ j z = y) ∧
      (∀ y, M.mem y D ↔ ∃ x, j x = y) ∧
      (∀ x, x.val = ground_map_l M wf (j x)) ∧ Smem_d I A D B ∧
      (∀ ν, M.IsOrdinal ν → M.CardinalLessOrEqual I N ν → M.CardinalLessOrEqual I D ν) := by
  let L := smdl_structure_l I (R := R) ground.1.2.1
  let wL : _root_.WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I ground.1 ground.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  let G (p : L.Domain) := M.mem p.val H
  let W := il_weak_names_l kN wL Q
  let E := ext_structure_l W G
  let n : Formula 1 2 := name_m (.bound 0) (.bound 1)
  have closed : n.FreeClosed := by simp -implicitDefEqProofs [n]
  let η : Env M 2 := ⟨fun i => [N,Q.val].get i,fun _ => N⟩
  let φ : UnarySchema 2 := {
    code := closedₛ[lr_rel_closed_l n closed _ _ rfl (fun _ => rfl)] lr_rel_m n (.bound 1) (fun i => .bound (([2,0] : List (Fin 3)).get i)) }
  have sat (t : L.Domain) : φ.denote η t.val ↔ Name_d L Q t :=
    (lr_rel_decode_l I ground.1 ground.2 trans n closed
      (⟨fun i => [Q,t].get i,fun _ => t⟩ : Env L 2) (η.push t.val) (.bound 1)
      (fun i => .bound (([2,0] : List (Fin 3)).get i)) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))).trans (name_sat_l L kN.1 _ _ _)
  obtain_dep ⟨S,spec⟩ := ZF.separation_exists_d Z φ η N
  have inside s (hs : M.mem s S) : M.mem s N := ((spec s).mp hs).1
  have names (s : L.Domain) : M.mem s.val S ↔ Name_d L Q s :=
    (spec s.val).trans ((and_iff_right s.property).trans (sat s))
  obtain_dep ⟨P,D,F,edges,ev⟩ := nv_eval_exists_l Z H S
  have pair := image_entry_iff_l (fun s : L.Domain => s.val)
    (fun _ _ h => Subtype.ext h) (smem_full_l I ground trans) (KP.exists_pair kN) Z.1
  have compare (t : L.Domain) (acc : Acc (Relation.TransGen L.mem) t) :
      ∀ {y x}, Rd_entry_d t.val y F → Val_d L Q G t x → ground_map_l M wf y = x := by
    induction acc with
    | intro t _ ih =>
      intro y x ty tx
      apply SG_set.ext
      intro z
      rw [ground_map_full_l, Model.Forcing.Internal.val_mem_l L tx]
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain_dep ⟨s,hs,st,sv⟩ := ((ev.graph_l.2 _ _ ty).2.2 v).mp hv
        let a : L.Domain := ⟨s,inside s hs⟩
        obtain_dep ⟨_,_,p,hp,ent⟩ := (edges.read s t.val).mp st
        have pN : M.mem p N := by
          obtain_dep ⟨r,pr,rt⟩ := ent
          obtain_dep ⟨_,b,_,hb,hr⟩ := pr
          exact trans b (trans r (trans t.val t.property r rt) b ((hr b).mpr (Or.inr rfl))) p
            ((hb p).mpr (Or.inr rfl))
        let b : L.Domain := ⟨p,pN⟩
        have ab : Entry_d L a b t := (pair a b t).mpr ent
        obtain_dep ⟨w,aw,_⟩ := val_exists_unique_l L wL (ground_setlike_l L) Q G ((names a).mp hs)
        exact ⟨a,b,ab,hp,(ih a (entry_descent_l L ab) sv aw).symm ▸ aw⟩
      · rintro ⟨a,b,ab,hb,az⟩
        have ht := (ev.function.bound_l ty).1
        have ha := (names a).mpr (name_entry_l L ((names t).mp ht) ab).1
        obtain_dep ⟨v,_,av⟩ := ev.function.2.1 a.val ha
        have e := (edges.read a.val t.val).mpr ⟨ha,ht,b.val,hb,(pair a b t).mp ab⟩
        exact ⟨v,((ev.graph_l.2 _ _ ty).2.2 v).mpr ⟨a.val,ha,e,av⟩,ih a (entry_descent_l L ab) av az⟩
  have empty : ∃ t, Name_d L Q t := by
    obtain_dep ⟨t,ht⟩ := KP.exists_empty kN
    exact ⟨t,name_empty_l L (KP.exists_pair kN) Q t ht⟩
  have read := ext_iff_l L wL (ground_setlike_l L) Q empty G
  have hall (x : E.Domain) : ∃ y, M.mem y D ∧ ground_map_l M wf y = x.val := by
    obtain_dep ⟨t,tx⟩ := (read x.val).mp x.property
    have ht := (names t).mpr (tx.elim fun _ h => h.1.1)
    obtain_dep ⟨y,hy,ty⟩ := ev.function.2.1 t.val ht
    exact ⟨y,hy,compare t (wL.apply t).transGen ty tx⟩
  obtain_dep ⟨j,spec⟩ := Classical.axiomOfChoice hall
  have val (x : E.Domain) : x.val = ground_map_l M wf (j x) := (spec x).2.symm
  have inject : Function.Injective j := fun a b h => Subtype.ext ((val a).trans ((congrArg (ground_map_l M wf) h).trans (val b).symm))
  have onto y : M.mem y D ↔ ∃ x, j x = y := by
    constructor
    · intro hy
      obtain_dep ⟨s,hs,sy⟩ := ev.onto y hy
      let t : L.Domain := ⟨s,inside s hs⟩
      obtain_dep ⟨x,tx,_⟩ := val_exists_unique_l L wL (ground_setlike_l L) Q G ((names t).mp hs)
      let v : E.Domain := ⟨x,(read x).mpr ⟨t,tx⟩⟩
      exact ⟨v,ground_map_injective_l M wf Z.1 ((val v).symm.trans (compare t (wL.apply t).transGen sy tx).symm)⟩
    · rintro ⟨x,rfl⟩
      exact (spec x).1
  obtain ⟨x⟩ := E.nonempty
  obtain_dep ⟨c₀,R₀,model,rel⟩ := smdl_membership_l I Z (X := D) ⟨j x,(spec x).1⟩
  have size ν (on : M.IsOrdinal ν) (h : M.CardinalLessOrEqual I N ν) : M.CardinalLessOrEqual I D ν := by
    obtain_dep ⟨i,inj⟩ := ZF.exists_inclusionInjection Z I inside
    obtain_dep ⟨g,gg⟩ := h
    exact ZF.ordinal_image_bound_l I Z on (ZF.exists_compositionInjection Z I inj gg)
      (fn0_function_l (ZF.modelsKP Z) ev.function) ev.onto
  refine_pack ⟨D,c₀,R₀,j,ev.transitive,inject,?_,onto,val,⟨model,rel⟩,size⟩
  intro x y
  constructor
  · intro hy
    obtain ⟨z,rfl⟩ := (onto y).mp (ev.transitive (j x) (spec x).1 y hy)
    exact ⟨z,by
      change z.val ∈ x.val
      rw [val z,val x]
      exact (ground_map_full_l M wf _ _).mpr ⟨j z,hy,rfl⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have h : ground_map_l M wf (j z) ∈ ground_map_l M wf (j x) := (val z) ▸ (val x) ▸ hz
    obtain_dep ⟨a,ha,e⟩ := (ground_map_full_l M wf _ _).mp h
    exact ground_map_injective_l M wf Z.1 e ▸ ha

end YesMetaZFC.SetTheory.Ideal
