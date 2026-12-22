import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.SetTheory.CollectionChoice

/-! # 从阶段模型表和共同过渡图收集实际双行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Cl_stage_marker_d / cl_stage_marker_m (N i X) in M using (Extensional M) :=
  ⟪∃ c R, rd_entry0_sat_l(i,c,N) ∧ kpair0_sat_l(c,X,R)⟫

private set_predicate Cl_stage_include_d / cl_stage_include_m (A i f) in M using (Extensional M) :=
  ⟪∃ X, rd_entry0_sat_l(i,X,A) ∧ Fn0_d(X,X,f) ∧ ∀ x ∈ X, rd_entry0_sat_l(x,x,f)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 将较早行的载体和逐点包含图收集为两张实际函数。
    两列的过渡腿是同一个共同箭头的限制，故这些包含图与整个阶段图交换。 -/
theoremₛ cl_limit_pair_rows_l {ω α T N G N' G' J}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T N G) (large : It_diagram_d I ω α T N' G')
    (rows : ∀ t c X R d Y S, Rd_entry_d t c N → Rd_entry_d t d N' →
      Smdl_d I c X R → Smdl_d I d Y S →
      Smem_d I c X R ∧ Smem_d I d Y S ∧ M.mem X Y ∧ M.MemberSubset X Y)
    (common : ∀ t s f g, It_map_d G t s f → It_map_d G' t s g → ∃ j, It_map_d J t s j ∧
      ∀ c X R d Y S, Rd_entry_d t c N → Rd_entry_d t d N' →
        Smdl_d I c X R → Smdl_d I d Y S →
        (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j) ∧
        (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ Rd_entry_d x y j))
    (images : ∀ t s j c X R d Y S, It_map_d J t s j → Rd_entry_d t c N → Rd_entry_d s d N →
      Smdl_d I c X R → Smdl_d I d Y S → Rd_entry_d X Y j) :
    ∃ A F, Il_pair_rows_d I α N G N' G' A F ∧
      (∀ t c X R, Rd_entry_d t c N → Smdl_d I c X R → Rd_entry_d t X A) ∧
      ∀ t X f x y, Rd_entry_d t X A → Rd_entry_d t f F →
        (Rd_entry_d x y f ↔ M.mem x X ∧ y = x) := by
  let φ : BinarySchema 1 := {code := closedₛ cl_stage_marker_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => N,fun _ => N⟩
  have sat t X : φ.denote ρ t X ↔ Cl_stage_marker_d N t X := readₛ cl_stage_marker_sat_l Z.1 ..
  obtain_dep ⟨_,A,af,ac⟩ := ZFC.collect_choice_l I CM φ ρ α (fun t ht => by
    obtain_dep ⟨c,X,R,tc,src⟩ := small.model_l Z ht
    exact ⟨X,(sat t X).mpr ⟨c,R,tc,src.1⟩⟩)
  have exactMark {t X c Y R} (tx : Rd_entry_d t X A) (tc : Rd_entry_d t c N) (src : Smdl_d I c Y R) :
      X = Y := by
    obtain_dep ⟨c',R',tc',tag⟩ := (sat t X).mp (ac t X tx)
    have eq := small.model_function.2 t c' c tc' tc
    exact (kpair_injective_l M (eq ▸ tag) src.1).1
  have mark t c X R (tc : Rd_entry_d t c N) (src : Smdl_d I c X R) : Rd_entry_d t X A := by
    chaseₛ [small]
  let ψ : BinarySchema 1 := {code := closedₛ cl_stage_include_m (.bound 2) (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  have sat' t f : ψ.denote η t f ↔ Cl_stage_include_d A t f := readₛ cl_stage_include_sat_l Z.1 ..
  obtain_dep ⟨_,F,ff,fc⟩ := ZFC.collect_choice_l I CM ψ η α (fun t ht => by
    obtain_dep ⟨X,_,tx⟩ := af.2.2 t ht
    obtain_dep ⟨c,_,_,_,_⟩ := small.model_l Z ht
    obtain_dep ⟨f,spec,read⟩ := smap_identity_l I Z (X := X) (c := c) hw
    exact ⟨f,(sat' t f).mpr ⟨X,tx,fn0_of_function_l K spec.1.1,fun x xx => (read x x).mpr ⟨xx,rfl⟩⟩⟩)
  have idGraph t X f x y (tx : Rd_entry_d t X A) (tf : Rd_entry_d t f F) :
      Rd_entry_d x y f ↔ M.mem x X ∧ y = x := by
    obtain_dep ⟨Y,ty,hf,point⟩ := (sat' t f).mp (fc t f tf)
    have eq := af.1.2 t Y X ty tx
    subst Y
    chaseₛ
  refine ⟨A,F,⟨af.1,af.2.1,ff.1,ff.2.1,?_,?_,?_⟩,mark,idGraph⟩
  · intro t X f c Y R d W S tx tf tc td mY mW
    have eq := exactMark tx tc mY
    subst X
    obtain_dep ⟨src,dst,yW,into⟩ := rows t c Y R d W S tc td mY mW
    obtain_dep ⟨D,tD,hf,_⟩ := (sat' t f).mp (fc t f tf)
    have eq := af.1.2 t D Y tD tx
    subst D
    have fn := fn0_function_l K hf
    refine ⟨yW,⟨fn.mono_target_l I into,fun a b x ax bx =>
      ((idGraph t Y f a x tx tf).mp ax).2.symm.trans ((idGraph t Y f b x tx tf).mp bx).2⟩,?_,?_⟩
    · chaseₛ
    · chaseₛ
  · intro t s g X Y tg tx sy
    have bound := large.order.bound t s (large.map_bound_l Z tg)
    obtain_dep ⟨c,X',R,tc,mx⟩ := small.model_l Z bound.1
    obtain_dep ⟨d,Y',S,sd,my⟩ := small.model_l Z bound.2
    obtain_dep ⟨b,W,U,tb,mw⟩ := large.model_l Z bound.1
    obtain_dep ⟨f,tf⟩ := small.map_l Z (large.map_bound_l Z tg)
    chaseₛ
  · chaseₛ [large, small]

end YesMetaZFC.SetTheory.Pmax
