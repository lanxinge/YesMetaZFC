import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 从原箭图的原子检查与覆盖恢复极限腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 交换且满覆盖的原子锥与前缀的实际直接极限同构。沿此同构读取每一条原腿，
    得到完整内部初等性，包括模型内部的全部公式码。 -/
theorem co_limit_legs_l {ω α T N G d Y S F : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (diag : It_diagram_d I ω α T N G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (target : Smdl_d I d Y S) (fn : M.IsSetFunction I F) (dom : M.IsDomainOf I α F)
    (typed : ∀ i f c X R, Rd_entry_d i f F → Rd_entry_d i c N → Smdl_d I c X R →
      M.IsSetInjectionFromTo I f X Y ∧ ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
        (Rd_entry_d x y R ↔ Rd_entry_d a b S))
    (comm : ∀ i j g f h, It_map_d G i j g → Rd_entry_d i f F → Rd_entry_d j h F →
      ∀ x y a, Rd_entry_d x y g → Rd_entry_d y a h → Rd_entry_d x a f)
    (cover : ∀ y, M.mem y Y → ∃ i f x, Rd_entry_d i f F ∧ Rd_entry_d x y f) :
    ∀ i f c X R, Rd_entry_d i f F → Rd_entry_d i c N → Smdl_d I c X R → Smap_d I ω c d X Y f := by
  obtain ⟨L,A,p,H,R₀,q,c₀,C,V,_,system,elem,quot,model⟩ :=
    it_branch_data_l Z hw diag (co_linear_full_l Z.1 diag.order linear) lim.2.1
  obtain ⟨D,nf⟩ := diag.family_l Z
  let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.existsE
    (.conj (kpair_m (.bound 4) (.bound 2) (.bound 1))
      (.conj (rd_entry_m (.bound 2) .newest (.bound 5)) (rd_entry_m (.bound 1) (.bound 3) .newest))))) }
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have sat u y : φ.denote ρ u y ↔ ∃ i x f, KPair_d M u i x ∧ Rd_entry_d i f F ∧ Rd_entry_d x y f := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M Z.1,rd_entry_sat_l Z.1]
    rfl
  have bound {u i x f} (uA : M.mem u A) (tag : KPair_d M u i x) (if₀ : Rd_entry_d i f F) :
      ∃ c X R, Rd_entry_d i c N ∧ Smdl_d I c X R ∧ M.mem x X ∧ M.IsSetInjectionFromTo I f X Y := by
    obtain ⟨c,X,R,ic,m⟩ := diag.model_l Z ((dom i).mpr ⟨f,if₀⟩)
    exact ⟨c,X,R,ic,m,(ep_at_read_l nf ic m.1).mp (system.tags.at_l uA tag),(typed i f c X R if₀ ic m).1⟩
  obtain ⟨r,rf,rs₀⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := A) (target := Y)
    (fun u uA => by
      obtain ⟨i,x,iα,tag,_⟩ := (system.tags.nodes u).mp uA
      obtain ⟨f,if₀⟩ := (dom i).mp iα
      obtain ⟨_,_,_,_,_,xX,ff⟩ := bound uA tag if₀
      obtain ⟨y,_,xy⟩ := ff.1.2.2 x xX
      exact ⟨y,(sat u y).mpr ⟨i,x,f,tag,if₀,xy⟩⟩)
    (fun u uA y z hy hz => by
      obtain ⟨i,x,f,tag,if₀,xy⟩ := (sat u y).mp hy
      obtain ⟨j,w,g,tag',jg,wz⟩ := (sat u z).mp hz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      have eq := fn.2 i f g if₀ jg
      obtain ⟨_,_,_,_,_,_,ff⟩ := bound uA tag if₀
      exact ff.1.1.2 x y z xy (eq.symm ▸ wz))
    (fun u y uA hy => by
      obtain ⟨i,x,f,tag,if₀,xy⟩ := (sat u y).mp hy
      obtain ⟨_,_,_,_,_,_,ff⟩ := bound uA tag if₀
      exact ff.1.output_mem_of_pairMember xy)
  have rs u y : Rd_entry_d u y r ↔ M.mem u A ∧
      ∃ i x f, KPair_d M u i x ∧ Rd_entry_d i f F ∧ Rd_entry_d x y f :=
    (rs₀ u y).trans (and_congr_right fun _ => sat u y)
  have val {u i x f y} (uy : Rd_entry_d u y r) (tag : KPair_d M u i x) (if₀ : Rd_entry_d i f F) :
      Rd_entry_d x y f := by
    obtain ⟨_,j,w,g,tag',jg,wy⟩ := (rs u y).mp uy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact fn.2 i g f jg if₀ ▸ wy
  obtain ⟨e,ei,law,rel,_⟩ := di_factor_embedding_l Z (relation := fun a b => Rd_entry_d a b S)
    system.system quot (fn0_of_function_l kp rf) (by
      intro u v a b uv ua vb
      obtain ⟨_,i,x,f,tag,if₀,xa⟩ := (rs u a).mp ua
      obtain ⟨_,j,y,h,tag',jh,yb⟩ := (rs v b).mp vb
      obtain ⟨_,_,g,ij,xy⟩ := (system.arrows u v i j x y tag tag').mp uv
      obtain ⟨_,_,_,_,_,_,ff⟩ := bound (rf.input_mem_of_pairMember ua) tag if₀
      exact ff.1.1.2 x a b xa (comm i j g f h ij if₀ jh x y b xy yb)) (by
      intro u v i a b ui vi ua vb
      obtain ⟨x,tag,_⟩ := system.tags.label_l ui
      obtain ⟨y,tag',_⟩ := system.tags.label_l vi
      obtain ⟨f,if₀⟩ := (dom i).mp (system.tags.projection.bound_l ui).2
      obtain ⟨c,X,R,ic,m,_,_⟩ := bound (rf.input_mem_of_pairMember ua) tag if₀
      obtain ⟨ff,atom⟩ := typed i f c X R if₀ ic m
      have xa := val ua tag if₀
      have yb := val vb tag' if₀
      exact ⟨⟨fun h => rf.1.2 v a b (h ▸ ua) vb,
        fun h => (I).unique ((ff.2 x y b (h ▸ xa) yb) ▸ tag) tag'⟩,
        (system.tags.relation_l tag tag').trans ((and_iff_right (rf.input_mem_of_pairMember ua)).trans
          ((and_iff_right (rf.input_mem_of_pairMember vb)).trans ((ep_rel_read_l nf ic m.1).trans (atom x y a b xa yb))))⟩)
  have bij : M.IsSetBijectionFromTo I e C Y := by
    refine ⟨ei,fun y yY => ?_⟩
    obtain ⟨i,f,x,if₀,xy⟩ := cover y yY
    have iα := (dom i).mpr ⟨f,if₀⟩
    obtain ⟨c,X,R,ic,m⟩ := diag.model_l Z iα
    obtain ⟨u,tag⟩ := (I).total i x
    have xX := (typed i f c X R if₀ ic m).1.1.input_mem_of_pairMember xy
    have uA := (system.tags.nodes u).mpr ⟨i,x,iα,tag,(ep_at_read_l nf ic m.1).mpr xX⟩
    obtain ⟨v,vC,uv⟩ := quot.projection.2.1 u uA
    exact ⟨v,vC,law u v y uv ((rs u y).mpr ⟨uA,i,x,f,tag,if₀,xy⟩)⟩
  have iso := smap_of_iso_l I Z hw model target bij rel
  have via u y : Rd_entry_d u y r ↔ M.mem u A ∧ ∃ v, Rd_entry_d u v q ∧ Rd_entry_d v y e := by
    refine ⟨fun uy => ?_,fun ⟨uA,v,uv,vy⟩ => ?_⟩
    · have uA := rf.input_mem_of_pairMember uy
      obtain ⟨v,_,uv⟩ := quot.projection.2.1 u uA
      exact ⟨uA,v,uv,law u v y uv uy⟩
    · obtain ⟨a,_,ua⟩ := rf.2.2 u uA
      exact (ei.1.1.2 v a y (law u v a uv ua) vy) ▸ ua
  intro i f c X R if₀ ic m
  have iα := (dom i).mpr ⟨f,if₀⟩
  obtain ⟨g,ge,gp⟩ := it_project_elementary_l Z hw diag system elem quot model iso via iα ic m
  have ff := (typed i f c X R if₀ ic m).1.1
  have eq : g = f := Fn0_d.ext_l Z.1 (fn0_of_function_l kp ge.1.1) (fn0_of_function_l kp ff) (by
    intro x xX
    obtain ⟨y,_,xy⟩ := ge.1.1.2.2 x xX
    obtain ⟨u,tag,uy⟩ := (gp.2 x y).mp xy
    exact ⟨y,xy,val uy tag if₀⟩)
  exact eq ▸ ge

end YesMetaZFC.SetTheory.Pmax
