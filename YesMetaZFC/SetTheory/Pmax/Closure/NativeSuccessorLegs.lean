import YesMetaZFC.SetTheory.Pmax.Closure.StageRoot
import YesMetaZFC.SetTheory.Pmax.Closure.StageSuccessorFans

/-! # 实际共同后继的全部祖先图、载体运输及限制式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 两组实际图同时描述共同入腿和逐行入腿。运输字句供原阶段运行检查直接读取。 -/
structure Cl_native_incoming_d (ω α Qs Gs H As β b N C D : M.Domain) : Prop where
  columns : M.IsDomainOf I ω C
  common : M.IsSetFunction I D ∧ M.IsDomainOf I α D
  fans : ∀ i Q G r Y, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i r C → Rd_entry_d i Y N →
    ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧ It_embedding_d I ω α Q G (v 0) Y (v 2) (v 3)
  restrict : ∀ t j i Q G r Y c X R (v : Fin 4 → M.Domain), Rd_entry_d t j D →
    Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i r C → Rd_entry_d i Y N → Rt_tuple_d v r →
    Rd_entry_d t c Q → Smdl_d I c X R → Rd_entry_d X Y j ∧
      ∀ f, Rd_entry_d t f (v 3) → ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ Rd_entry_d x y j
  marks : ∀ t j δ a, Rd_entry_d t j D → Rd_entry_d t δ H → Rd_entry_d t a As →
    Rd_entry_d δ β j ∧ Rd_entry_d a b j ∧ ∀ x, M.mem x δ → Rd_entry_d x x j

/-- 在同一内部前段复合全部共同箭头与逐行箭头，并证明后者逐点等于前者的限制。 -/
theorem cl_native_successor_legs_l {ω Ω z E α T Qs Gs H As L P k δ a F N J X β b F' N' J' V S j : M.Domain}
    (hw : M.IsOmega ω) (len : M.SuccessorOf α k) (uniform : Sc_uniform_schema_d M ω)
    (run : Cl_stage_run_native_d K ω Ω z E α T Qs Gs H As L P)
    (old : Cl_stage_package_d K ω z E Qs H As k (fun i : Fin 6 => [δ,a,F,N,J,X].get i))
    (next : Cl_countable_rows_native_d K ω z β b E F' N' J' V)
    (od : M.IsOrdinal δ) (jfn : M.IsSetFunctionFromTo I j X V)
    (jδ : Rd_entry_d δ β j) (ja : Rd_entry_d a b j) (fix : ∀ x, M.mem x δ → Rd_entry_d x x j)
    (sf : M.IsSetFunction I S) (sd : M.IsDomainOf I ω S)
    (image : ∀ i A, Rd_entry_d i A N' ↔ ∃ Y, Rd_entry_d i Y N ∧ Rd_entry_d Y A j)
    (legs : ∀ i Y A f c R d U, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f S →
      Smem_d I c Y R → Smem_d I d A U → Smap_d I ω c d Y A f ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x Y ∧ Rd_entry_d x y j) :
    ∃ C D, Cl_native_incoming_d K ω α Qs Gs H As β b N' C D ∧ Rd_entry_d k j D := by
  obtain_dep ⟨qf,qd,gf,gd,af,_,diag,⟨_,pd,packs⟩,common,carrier,mv,fx,pr,lin,hf,_,lf,ld,id₀,_,strict⟩ := run
  obtain_dep ⟨kδ,ka,rows,atLast⟩ := old
  change Rd_entry_d k δ H at kδ
  change Rd_entry_d k a As at ka
  obtain_dep ⟨_,_,nf,_,_,_,_,_,union⟩ := rows.1
  obtain_dep ⟨_,_,nf',nd',_,_,_,_,_⟩ := next.1
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain_dep ⟨Q,oq⟩ := (qd o).mp ow
  obtain_dep ⟨G,og⟩ := (gd o).mp ow
  have ord := (diag o Q G oq og).order
  have le t (ht : M.mem t α) : M.mem t k ∨ t = k := ((len t).mp ht).imp id (K.1.eq_of_same_members t k)
  have toLast t (ht : M.mem t α) : Rd_entry_d t k T :=
    (le t ht).elim (lin t k len.predecessor_mem) (fun e => e.symm ▸ ord.refl k len.predecessor_mem)
  obtain_dep ⟨D,df,dd,edges⟩ := cl_last_legs_kp_l K ord lf ld (e := j) toLast
  obtain_dep ⟨C,cf,cd,fans⟩ := cl_successor_fans_kp_l K uniform qf qd gf gd diag toLast nf' nd'
    (fun i A ia => by obtain_dep ⟨c,R,_,sm,_,_⟩ := next.root_fields_l K ia; exact ⟨c,R,sm⟩)
    atLast sf sd (fun i Y A f c R d S iy ia if₀ sy sa => (legs i Y A f c R d S iy ia if₀ sy sa).1)
  have known {t g h} (tg : It_map_d L t k g) (th : It_map_d L t k h) : g = h := by
    obtain_dep ⟨p,tag,pg⟩ := tg
    obtain_dep ⟨q,tag',qh⟩ := th
    exact lf.2 p g h pg (kpair_unique_l M K.1 tag' tag ▸ qh)
  have res {i Q G t g p c Y R : M.Domain} (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
      (tg : It_map_d L t k g) (tp : It_map_d G t k p) (tc : Rd_entry_d t c Q) (sm : Smdl_d I c Y R) :
      ∀ x y, Rd_entry_d x y p ↔ M.mem x Y ∧ Rd_entry_d x y g := by
    obtain_dep ⟨g',tg',read⟩ := common i i Q G Q G iq ig iq ig t k p p tp tp
    exact known tg' tg ▸ (read c Y R c Y R tc tc sm sm).1
  have kLast : Rd_entry_d k j D := by
    obtain_dep ⟨p,tag,pt⟩ := toLast k len.predecessor_mem
    obtain_dep ⟨g,pg⟩ := (ld p).mp pt
    have kg : It_map_d L k k g := ⟨p,tag,pg⟩
    refine (edges k j).mpr ⟨g,kg,jfn.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨i,iw,Y,iy,xY⟩ := (union x).mp (jfn.input_mem_of_pairMember xy)
      obtain_dep ⟨Q,iq⟩ := (qd i).mp iw
      obtain_dep ⟨G,ig⟩ := (gd i).mp iw
      obtain_dep ⟨c,W,R,iw₀,kc,sm⟩ := atLast i Q iq
      have eq := nf.2 i Y W iy iw₀
      subst Y
      let d := diag i Q G iq ig
      obtain_dep ⟨f,pf⟩ := (d.map_domain p).mp pt
      have kf : It_map_d G k k f := ⟨p,tag,pf⟩
      obtain_dep ⟨x',_,xx'⟩ := (d.elementary k k f c W R c W R kf kc kc sm.1 sm.1).1.1.2.2 x xY
      have eq := d.identity k f kf x x' xx'
      exact ⟨x,((res iq ig kg kf kc sm.1 x x).mp (eq.symm ▸ xx')).2,xy⟩
    · rintro ⟨u,xu,uy⟩
      exact (id₀ k g kg x u xu).symm ▸ uy
  refine ⟨C,D,⟨cd,⟨df,dd⟩,?_,?_,?_⟩,kLast⟩
  · intro i Q G r A iq ig ir ia
    obtain ⟨f,if₀⟩ := (sd i).mp ((nd' i).mpr ⟨A,ia⟩)
    obtain_dep ⟨v,tag,eq,sm,fan,_⟩ := fans i Q G r A f iq ig ir ia if₀
    exact ⟨v,tag,eq,sm,fan⟩
  · intro t h i Q G r A c Y R v th iq ig ir ia tag tc sy
    obtain_dep ⟨g,tg,comp⟩ := (edges t h).mp th
    obtain ⟨f,if₀⟩ := (sd i).mp ((nd' i).mpr ⟨A,ia⟩)
    obtain_dep ⟨w,tag',eq,dest,_,fan⟩ := fans i Q G r A f iq ig ir ia if₀
    have eqv := rt_tuple_inj_l tag' tag
    subst w
    obtain_dep ⟨d,W,T,iw,kd,src⟩ := atLast i Q iq
    obtain_dep ⟨W',iw',wa⟩ := (image i A).mp ia
    have eqW := nf.2 i W' W iw' iw
    have cW := carrier i Q t k g c Y R d W T iq tg tc kd sy src.1
    refine ⟨(comp.2 Y A).mpr ⟨W,cW,eqW ▸ wa⟩,?_⟩
    intro p tp x y
    obtain_dep ⟨u,tu,cu⟩ := (fan t p).mp tp
    have read := res iq ig tg tu tc sy
    have read' := (legs i W A f d T (v 0) (v 2) iw ia if₀ src dest).2
    have typ := (diag i Q G iq ig).elementary t k u c Y R d W T tu tc kd sy src.1
    constructor
    · intro xy
      obtain_dep ⟨m,xm,my⟩ := (cu.2 x y).mp xy
      exact ⟨((read x m).mp xm).1,(comp.2 x y).mpr ⟨m,((read x m).mp xm).2,((read' m y).mp my).2⟩⟩
    · rintro ⟨xY,xy⟩
      obtain_dep ⟨m,xm,my⟩ := (comp.2 x y).mp xy
      have xu := (read x m).mpr ⟨xY,xm⟩
      exact (cu.2 x y).mpr ⟨m,xu,(read' m y).mpr ⟨typ.1.1.output_mem_of_pairMember xu,my⟩⟩
  · intro t h ρ p th tρ tp
    obtain_dep ⟨g,tg,comp⟩ := (edges t h).mp th
    have ht := (dd t).mpr ⟨h,th⟩
    obtain_dep ⟨r,tr⟩ := (pd t).mp ht
    obtain_dep ⟨v,_,_,_,_,chart⟩ := packs t r tr
    obtain_dep ⟨c,Y,R,_,tc,src⟩ := chart o Q oq
    let d := diag o Q G oq og
    obtain_dep ⟨s,tag,st⟩ := toLast t ht
    obtain_dep ⟨u,su⟩ := (d.map_domain s).mp st
    have tu : It_map_d G t k u := ⟨s,tag,su⟩
    have read := res oq og tg tu tc src.1
    have ρδ := ((read ρ δ).mp (mv o G t k u ρ δ og tu tρ kδ)).2
    have pa := ((read p a).mp (pr o G t k u p a og tu tp ka)).2
    refine ⟨(comp.2 ρ β).mpr ⟨δ,ρδ,jδ⟩,(comp.2 p b).mpr ⟨a,pa,ja⟩,?_⟩
    intro x xρ
    have xδ : M.mem x δ := (le t ht).elim
      (fun l => od.transitive ρ (strict t k ρ δ l tρ kδ) x xρ)
      (fun e => (hf.2 k ρ δ (e ▸ tρ) kδ) ▸ xρ)
    exact (comp.2 x x).mpr ⟨x,((read x x).mp (fx o G t k u ρ og tu tρ x xρ)).2,fix x xδ⟩

end YesMetaZFC.SetTheory.Pmax
