import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportLimit

/-! # 同一序数迭代图在内部极限指标处的直接极限 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 把同一序数有向图截到一个初段，所有函数和关系均取原图的限制。 -/
private theorem nm_ord_cut_l {ℓ L B p F V α : M.Domain}
    (sys : Di_system_d ℓ L B p F V) (oa : M.IsOrdinal α) (sub : M.MemberSubset α ℓ)
    (ord : ∀ i j, Rd_entry_d i j L ↔ M.mem i ℓ ∧ M.mem j ℓ ∧ (i = j ∨ M.mem i j)) :
    ∃ L₀ B₀ p₀ F₀ V₀, Di_system_d α L₀ B₀ p₀ F₀ V₀ ∧
      (∀ x, M.mem x B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p) ∧
      (∀ x i, Rd_entry_d x i p₀ ↔ M.mem x B₀ ∧ Rd_entry_d x i p) ∧
      (∀ x y, Rd_entry_d x y F₀ ↔ M.mem x B₀ ∧ M.mem y B₀ ∧ Rd_entry_d x y F) ∧
      ∀ x y, Rd_entry_d x y V₀ ↔ M.mem x B₀ ∧ M.mem y B₀ ∧ Rd_entry_d x y V := by
  let kp := ZF.modelsKP Z
  have restrict A T : ∃ S, ∀ x y, Rd_entry_d x y S ↔ M.mem x A ∧ M.mem y A ∧ Rd_entry_d x y T := by
    let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)}
    let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
    obtain ⟨S,_,r⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ A
    exact ⟨S,fun x y => (r x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)⟩
  let ψ : UnarySchema 2 := {code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 2)))}
  let ρ : Env M 2 := ⟨Fin.cases p (fun _ => α),fun _ => α⟩
  have read x : ψ.denote ρ x ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨B₀,hs⟩ := ZF.separation_exists_d Z ψ ρ B
  have tags x : M.mem x B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d x i p :=
    (hs x).trans ⟨fun h => (read x).mp h.2,fun ⟨i,hi,xi⟩ => ⟨(sys.index.bound_l xi).1,(read x).mpr ⟨i,hi,xi⟩⟩⟩
  obtain ⟨p₀,hp⟩ := ZF.exists_restriction Z I p B₀
  let fp := fn0_function_l kp sys.index
  have fp₀ : Fn0_d B₀ α p₀ := (fn0_of_function_l kp (hp.isSetFunctionFromTo fp (fun x hx => ((hs x).mp hx).1))).retarget_l
    (fun x i xi => by
      obtain ⟨j,hj,xj⟩ := (tags x).mp ((hp.2 x i).mp xi).1
      exact fp.1.2 x j i xj ((hp.2 x i).mp xi).2 ▸ hj)
  obtain ⟨L₀,l⟩ := restrict α L
  obtain ⟨F₀,f⟩ := restrict B₀ F
  obtain ⟨V₀,v⟩ := restrict B₀ V
  have refl i (hi : M.mem i α) := (l i i).mpr ⟨hi,hi,sys.order.refl i (sub i hi)⟩
  have lo : Di_order_d α L₀ := ⟨refl,fun i j k ij jk =>
    (l i k).mpr ⟨((l i j).mp ij).1,((l j k).mp jk).2.1,
      sys.order.trans i j k ((l i j).mp ij).2.2 ((l j k).mp jk).2.2⟩,fun i j ij => ⟨((l i j).mp ij).1,((l i j).mp ij).2.1⟩,
    fun i j hi hj => by
      rcases oa.wellOrder.linear.compare i hi j hj with eq | lt | gt
      · exact ⟨j,hj,(Z.1.eq_of_same_members i j eq).symm ▸ refl j hj,refl j hj⟩
      · exact ⟨j,hj,(l i j).mpr ⟨hi,hj,(ord i j).mpr ⟨sub i hi,sub j hj,Or.inr lt⟩⟩,refl j hj⟩
      · exact ⟨i,hi,refl i hi,(l j i).mpr ⟨hj,hi,(ord j i).mpr ⟨sub j hj,sub i hi,Or.inr gt⟩⟩⟩⟩
  refine ⟨L₀,B₀,p₀,F₀,V₀,⟨lo,fp₀,fun x y xy => ⟨((f x y).mp xy).1,((f x y).mp xy).2.1⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,tags,hp.2,f,v⟩
  · intro x y i j xi yj xy
    exact (l i j).mpr ⟨(fp₀.bound_l xi).2,(fp₀.bound_l yj).2,
      sys.forward x y i j ((hp.2 x i).mp xi).2 ((hp.2 y j).mp yj).2 ((f x y).mp xy).2.2⟩
  · exact fun x hx => (f x x).mpr ⟨hx,hx,sys.identity x ((hs x).mp hx).1⟩
  · exact fun x y z xy yz => (f x z).mpr ⟨((f x y).mp xy).1,((f y z).mp yz).2.1,
      sys.comp x y z ((f x y).mp xy).2.2 ((f y z).mp yz).2.2⟩
  · intro x i j xi ij
    obtain ⟨y,yj,xy⟩ := sys.total x i j ((hp.2 x i).mp xi).2 ((l i j).mp ij).2.2
    have hy := (tags y).mpr ⟨j,((l i j).mp ij).2.1,yj⟩
    exact ⟨y,(hp.2 y j).mpr ⟨hy,yj⟩,(f x y).mpr ⟨(fp₀.bound_l xi).1,hy,xy⟩⟩
  · exact fun x y z j yj zj xy xz => sys.unique x y z j ((hp.2 y j).mp yj).2 ((hp.2 z j).mp zj).2
      ((f x y).mp xy).2.2 ((f x z).mp xz).2.2
  · exact fun x y z i xi yi xz yz => sys.injective x y z i ((hp.2 x i).mp xi).2 ((hp.2 y i).mp yi).2
      ((f x z).mp xz).2.2 ((f y z).mp yz).2.2
  · intro x y xy
    obtain ⟨hx,hy,r⟩ := (v x y).mp xy
    obtain ⟨i,xi,yi⟩ := sys.locality x y r
    exact ⟨i,(hp.2 x i).mpr ⟨hx,xi⟩,(hp.2 y i).mpr ⟨hy,yi⟩⟩
  · intro x y i a b j xi yi aj bj xa yb
    exact (v x y).trans ((and_iff_right (fp₀.bound_l xi).1).trans ((and_iff_right (fp₀.bound_l yi).1).trans
      ((sys.relation x y i a b j ((hp.2 x i).mp xi).2 ((hp.2 y i).mp yi).2 ((hp.2 a j).mp aj).2
        ((hp.2 b j).mp bj).2 ((f x a).mp xa).2.2 ((f y b).mp yb).2.2).trans
        (((and_iff_right (fp₀.bound_l aj).1).trans (and_iff_right (fp₀.bound_l bj).1)).symm.trans (v a b).symm))))

def Nm_ord_past_d (α p F V A R : M.Domain) : Prop :=
  ∃ L₀ B₀ p₀ F₀ V₀ e₀, Di_system_d α L₀ B₀ p₀ F₀ V₀ ∧ Di_limit_d B₀ p₀ F₀ V₀ e₀ A R ∧
    (∀ b, M.mem b B₀ ↔ ∃ i, M.mem i α ∧ Rd_entry_d b i p) ∧
    (∀ b i, Rd_entry_d b i p₀ ↔ M.mem b B₀ ∧ Rd_entry_d b i p) ∧
    (∀ b v, Rd_entry_d b v F₀ ↔ M.mem b B₀ ∧ M.mem v B₀ ∧ Rd_entry_d b v F) ∧
    (∀ b v, Rd_entry_d b v V₀ ↔ M.mem b B₀ ∧ M.mem v B₀ ∧ Rd_entry_d b v V) ∧
    ∀ b v, Rd_entry_d b v e₀ ↔ M.mem b B₀ ∧ M.mem v A ∧ Rd_entry_d b v F

/-- 原带标签图中的每个极限节点，沿原箭头就是所有严格前驱的直接极限。 -/
theorem nm_frame_limit_node_l {ω κ ℓ U X L B p F V g Y K α d A R : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal α) (ol : M.IsOrdinal ℓ) (hα : M.mem α ℓ)
    (frame : Nm_limit_frame_d Z ω κ ℓ U X L B p F V g Y K)
    (stage : Di_stage_d I B p V α d A R) : Nm_ord_past_d α p F V A R := by
  let kp := ZF.modelsKP Z
  obtain ⟨_,G,_,_,_,_,q,C,T,_,e,_,_,_,_,_,_,_,_,_,_,_,sys,limit,_,_,ord,row,step,_,_⟩ := frame
  have sub := ol.transitive α hα
  obtain ⟨L₀,B₀,p₀,F₀,V₀,cut,tags,ps,fs,vs⟩ := nm_ord_cut_l Z sys lim.1 sub ord
  let ψ : BinarySchema 2 := {code := closedₛ .conj (.mem .newest (.bound 2)) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => F),fun _ => F⟩
  have read b v : ψ.denote ρ b v ↔ M.mem v A ∧ Rd_entry_d b v F := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨e₀,fe,es⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := B₀) (target := A) (by
    intro b hb
    obtain ⟨i,hi,bi⟩ := (tags b).mp hb
    obtain ⟨v,vα,bv⟩ := sys.total b i α bi ((ord i α).mpr ⟨sub i hi,hα,Or.inr hi⟩)
    exact ⟨v,(read b v).mpr ⟨(stage.2.1 v).mpr ⟨(sys.index.bound_l vα).1,vα⟩,bv⟩⟩)
    (fun b _ u v hu hv => sys.unique b u v α ((stage.2.1 u).mp ((read b u).mp hu).1).2
      ((stage.2.1 v).mp ((read b v).mp hv).1).2 ((read b u).mp hu).2 ((read b v).mp hv).2)
    (fun b v _ h => ((read b v).mp h).1)
  have graph b v := (es b v).trans (and_congr_right fun _ => read b v)
  have idx v (hv : M.mem v A) := ((stage.2.1 v).mp hv).2
  have move {a b x y} (ab : Rd_entry_d a b F₀) (ax : Rd_entry_d a x e₀) (by₀ : Rd_entry_d b y e₀) : x = y := by
    obtain ⟨_,hx,fax⟩ := (graph a x).mp ax
    obtain ⟨_,hy,fby⟩ := (graph b y).mp by₀
    exact sys.unique a x y α (idx x hx) (idx y hy) fax (sys.comp a b y ((fs a b).mp ab).2.2 fby)
  refine ⟨L₀,B₀,p₀,F₀,V₀,e₀,cut,⟨fn0_of_function_l kp fe,?_,?_,?_,stage.1.2.2.2,stage.1.2.2.1⟩,tags,ps,fs,vs,graph⟩
  · intro v
    refine ⟨fun hv => ?_,fun ⟨b,bv⟩ => ((graph b v).mp bv).2.1⟩
    have vα := idx v hv
    obtain ⟨x,_,vx⟩ := limit.projection.2.1 v (sys.index.bound_l vα).1
    obtain ⟨_,t,ht,tx⟩ := (row α x).mp ⟨v,vα,vx⟩
    obtain ⟨i,hi,ht⟩ := nm_term_bound_l Z hw lim ht
    obtain ⟨b,bi,bx⟩ := (row i x).mpr ⟨sub i hi,t,ht,tx⟩
    exact ⟨b,(graph b v).mpr ⟨(tags b).mpr ⟨i,hi,bi⟩,hv,
      (step b v i α x x bi vα bx vx).mpr ⟨(ord i α).mpr ⟨sub i hi,hα,Or.inr hi⟩,rfl⟩⟩⟩
  · intro a b x y ax by₀
    refine ⟨fun eq => ?_,fun ⟨u,au,bu⟩ => ?_⟩
    · obtain ⟨i,u,v,ui,vi,au,bv⟩ := cut.common_l (fe.input_mem_of_pairMember ax) (fe.input_mem_of_pairMember by₀)
      obtain ⟨z,hz,uz⟩ := fe.2.2 u (cut.bound a u au).2
      obtain ⟨w,hw,vw⟩ := fe.2.2 v (cut.bound b v bv).2
      have zw := (move au ax uz).symm.trans (eq.trans (move bv by₀ vw))
      have uv := sys.injective u v z i ((ps u i).mp ui).2 ((ps v i).mp vi).2
        ((graph u z).mp uz).2.2 (zw.symm ▸ ((graph v w).mp vw).2.2)
      exact ⟨u,au,uv.symm ▸ bv⟩
    · obtain ⟨z,_,uz⟩ := fe.2.2 u (cut.bound a u au).2
      exact (move au ax uz).trans (move bu by₀ uz).symm
  · intro a b x y ax by₀
    have same {i u v} (ui : Rd_entry_d u i p₀) (vi : Rd_entry_d v i p₀) (au : Rd_entry_d a u F₀)
        (bv : Rd_entry_d b v F₀) : Rd_entry_d x y R ↔ Rd_entry_d u v V₀ := by
      obtain ⟨z,hz,uz⟩ := fe.2.2 u (cut.bound a u au).2
      obtain ⟨w,hw,vw⟩ := fe.2.2 v (cut.bound b v bv).2
      have xz := move au ax uz
      have yw := move bv by₀ vw
      refine ⟨fun xy => ?_,fun uv => ?_⟩
      · have zw := ((stage.2.2 z w).mp (xz ▸ yw ▸ xy)).2.2
        exact (vs u v).mpr ⟨(cut.bound a u au).2,(cut.bound b v bv).2,
          (sys.relation u v i z w α ((ps u i).mp ui).2 ((ps v i).mp vi).2 (idx z hz) (idx w hw)
            ((graph u z).mp uz).2.2 ((graph v w).mp vw).2.2).mpr zw⟩
      · have zw := (sys.relation u v i z w α ((ps u i).mp ui).2 ((ps v i).mp vi).2 (idx z hz) (idx w hw)
          ((graph u z).mp uz).2.2 ((graph v w).mp vw).2.2).mp ((vs u v).mp uv).2.2
        exact xz.symm ▸ yw.symm ▸ (stage.2.2 z w).mpr ⟨hz,hw,zw⟩
    refine ⟨fun xy => ?_,fun ⟨i,u,v,ui,vi,au,bv,uv⟩ => (same ui vi au bv).mpr uv⟩
    obtain ⟨i,u,v,ui,vi,au,bv⟩ := cut.common_l (fe.input_mem_of_pairMember ax) (fe.input_mem_of_pairMember by₀)
    exact ⟨i,u,v,ui,vi,au,bv,(same ui vi au bv).mp xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
