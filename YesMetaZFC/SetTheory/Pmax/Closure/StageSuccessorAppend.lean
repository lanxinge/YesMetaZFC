import YesMetaZFC.SetTheory.Pmax.Closure.StageSuccessorFans
import YesMetaZFC.SetTheory.Pmax.Closure.CommonNextTable

/-! # 采用指定正集的真实后继运行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 用包含指定正集的同时超幂延长运行。新末边给出原理想的全部种子检验。 -/
theorem Cl_stage_run_d.successor_append_l
    {ω Ω z α T Qs Gs H As L E k δ a F N J X i Y U A : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (ef : M.IsSetFunction I E) (hk : M.SuccessorOf α k)
    (old : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) (kδ : Rd_entry_d k δ H) (ka : Rd_entry_d k a As)
    (atLast : ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d k c Q ∧ Smem_d I c Y R)
    (iy : Rd_entry_d i Y N) (iu : Rd_entry_d i U J) (ay : M.mem A Y) (pos : Ideal.Id_pos_d δ U A) :
    ∃ η V Qs' Gs' H' As' L' β b F' N' J' X' j W, M.SuccessorOf η α ∧
      Cl_stage_run_d CM ω Ω z η V Qs' Gs' H' As' L' E ∧
      Cl_stage_prefix_d α T Qs Gs H As L V Qs' Gs' H' As' L' ∧
      Cl_limit_row_table_d CM ω Ω z β b E F' N' J' X' ∧ Rd_entry_d α β H' ∧ Rd_entry_d α b As' ∧
      It_map_d L' k α j ∧ M.IsSetInjectionFromTo I j X X' ∧ M.mem δ β ∧ M.mem A W ∧
      (∀ i U B, Rd_entry_d i U J → M.mem B U → ¬ M.mem B W) ∧
      (∀ B y, M.MemberSubset B δ → Rd_entry_d B y j → (M.mem δ y ↔ M.mem B W)) := by
  let cols := h.toCl_stage_columns_d
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨Q₀,oq⟩ := (h.models.2 o).mp ow
  obtain ⟨G₀,og⟩ := (h.arrows.2 o).mp ow
  have ord := (h.diagram o Q₀ G₀ oq og).order
  have last t (ht : M.mem t α) : M.mem t k ∨ t = k :=
    ((hk t).mp ht).imp id (Z.1.eq_of_same_members t k)
  have toLast t (ht : M.mem t α) : Rd_entry_d t k T :=
    (last t ht).elim (h.linear t k hk.predecessor_mem) (fun e => e.symm ▸ ord.refl k hk.predecessor_mem)
  obtain_dep ⟨_,W,_,aW,sub,u,norm,avoid⟩ := old.seed_l CM hw iy iu ay pos
  obtain_dep ⟨_,_,_,_,_,_,_,X',_,β,j,b,F',N',J',S,_,_,_,βΩ,_,_,_,_,next,inj,_,δβ,less,fix,ab,
    carriers,_,⟨sf,sd⟩,tail,_,seed⟩ := old.simultaneous_next_l CM wf hw zero hΩ ef sub u norm avoid
  obtain_dep ⟨D,df,dd,edges⟩ := cl_last_legs_kp_l K ord h.common_keys.1 h.common_keys.2 (e := j) toLast
  obtain_dep ⟨C,cf,cd,fans⟩ := cols.successor_fans_l CM toLast next atLast sf sd
    (fun i Y A f c R d V iy ia if₀ sy sa => (tail i Y A f c R d V iy ia if₀ sy sa).1)
  have known {t g g' : M.Domain} (tg : It_map_d L t k g) (tg' : It_map_d L t k g') : g = g' := by
    obtain_dep ⟨p,tag,pg⟩ := tg
    obtain_dep ⟨q,tag',qg⟩ := tg'
    exact h.common_keys.1.2 p g g' pg (kpair_unique_l M Z.1 tag' tag ▸ qg)
  have restrict {i Q G t g p c Y R : M.Domain} (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs)
      (tg : It_map_d L t k g) (tp : It_map_d G t k p) (tc : Rd_entry_d t c Q) (sm : Smdl_d I c Y R) :
      ∀ x y, Rd_entry_d x y p ↔ M.mem x Y ∧ Rd_entry_d x y g := by
    obtain_dep ⟨g',tg',read⟩ := h.common i i Q G Q G iq ig iq ig t k p p tp tp
    exact known tg' tg ▸ (read c Y R c Y R tc tc sm sm).1
  have higher t ε (tε : Rd_entry_d t ε H) : M.mem ε β := by
    rcases last t ((h.heights.2 t).mpr ⟨ε,tε⟩) with tk | tk
    · obtain_dep ⟨l,il⟩ := (next.ideals.2 o).mp ow
      obtain_dep ⟨Y,iy⟩ := (next.models.2 o).mp ow
      obtain_dep ⟨_,_,_,row,_⟩ := next.theory o Y l iy il
      exact row.limit.1.transitive δ less ε (h.strict t k ε δ tk tε kδ)
    · subst t
      exact h.heights.1.2 k δ ε kδ tε ▸ less
  have incoming : Cl_stage_incoming_d CM ω Ω z α Qs Gs H As E β b F' N' J' X' C D := by
    refine ⟨⟨cf,cd⟩,⟨df,dd⟩,?_,?_⟩
    · intro l Q G r Y iq ig ir iY
      obtain ⟨f,if₀⟩ := (sd l).mp ((h.models.2 l).mpr ⟨Q,iq⟩)
      obtain_dep ⟨v,tag,eq,sm,fan,_⟩ := fans l Q G r Y f iq ig ir iY if₀
      exact ⟨v,tag,eq,sm,fan⟩
    · intro t v ε a₀ F₀ N₀ J₀ X₀ tv source tε ta stage
      obtain_dep ⟨g,tg,comp⟩ := (edges t v).mp tv
      have ht := (dd t).mpr ⟨v,tv⟩
      have marks : Rd_entry_d ε β v ∧ Rd_entry_d a₀ b v ∧ ∀ x, M.mem x ε → Rd_entry_d x x v := by
        obtain_dep ⟨s,ts⟩ := (h.diagram o Q₀ G₀ oq og).map_l Z (toLast t ht)
        obtain_dep ⟨c,B,R,ib,tc,sm⟩ := stage o Q₀ oq
        have read := restrict oq og tg ts tc sm.1
        have th : Rd_entry_d ε δ g := ((read ε δ).mp (h.move o G₀ t k s ε δ og ts tε kδ)).2
        have tp : Rd_entry_d a₀ a g := ((read a₀ a).mp (h.parameter o G₀ t k s a₀ a og ts ta ka)).2
        refine ⟨(comp.2 ε β).mpr ⟨δ,th,δβ⟩,(comp.2 a₀ b).mpr ⟨a,tp,ab⟩,?_⟩
        intro x xε
        have xδ : M.mem x δ := by
          rcases last t ht with tk | tk
          · obtain ⟨J₁,iI⟩ := (old.ideals.2 o).mp ow
            obtain_dep ⟨B,iB⟩ := (old.models.2 o).mp ow
            obtain_dep ⟨_,_,_,row,_⟩ := old.theory o B J₁ iB iI
            exact row.limit.1.transitive ε (h.strict t k ε δ tk tε kδ) x xε
          · subst t
            exact h.heights.1.2 k ε δ tε kδ ▸ xε
        exact (comp.2 x x).mpr ⟨x,((read x x).mp (h.fix o G₀ t k s ε og ts tε x xε)).2,fix x xδ⟩
      refine ⟨marks.1,marks.2.1,marks.2.2,?_⟩
      intro l Y B iY iB
      have lw := (source.models.2 l).mpr ⟨Y,iY⟩
      obtain_dep ⟨Q,iq⟩ := (h.models.2 l).mp lw
      obtain_dep ⟨G,ig⟩ := (h.arrows.2 l).mp lw
      obtain_dep ⟨r,ir⟩ := (cd l).mp lw
      obtain ⟨f,if₀⟩ := (sd l).mp lw
      obtain_dep ⟨w,tag,eq,sm,fan,read⟩ := fans l Q G r B f iq ig ir iB if₀
      obtain_dep ⟨p,tp⟩ := (fan.domain t).mp ht
      obtain_dep ⟨s,ts,ce⟩ := (read t p).mp tp
      obtain_dep ⟨c,Y₀,R,iy₀,tc,src⟩ := stage l Q iq
      have ey := source.models.1.2 l Y₀ Y iy₀ iY
      subst Y₀
      obtain_dep ⟨d,Y₁,V,iy₁,kd,dst⟩ := atLast l Q iq
      have image := h.carrier l Q t k g c Y R d Y₁ V iq tg tc kd src.1 dst.1
      obtain_dep ⟨Y₂,iy₂,yB⟩ := (carriers l B).mp iB
      have mid := old.models.1.2 l Y₂ Y₁ iy₂ iy₁
      have target : Rd_entry_d Y B v := (comp.2 Y B).mpr ⟨Y₁,image,mid ▸ yB⟩
      have oldRead := restrict iq ig tg ts tc src.1
      have tailRead := (tail l Y₁ B f d V (w 0) (w 2) iy₁ iB if₀ dst sm).2
      have stageMap := (h.diagram l Q G iq ig).elementary t k s c Y R d Y₁ V ts tc kd src.1 dst.1
      refine_pack ⟨target,Q,G,r,p,c,R,w,iq,ig,ir,tag,tp,tc,src,fun x y => ?_⟩
      refine (ce.2 x y).trans ⟨?_,?_⟩
      · rintro ⟨z,xz,zy⟩
        obtain_dep ⟨hx,gxz⟩ := (oldRead x z).mp xz
        exact ⟨hx,(comp.2 x y).mpr ⟨z,gxz,((tailRead z y).mp zy).2⟩⟩
      · rintro ⟨hx,xy⟩
        obtain_dep ⟨z,gxz,zy⟩ := (comp.2 x y).mp xy
        have xz := (oldRead x z).mpr ⟨hx,gxz⟩
        exact ⟨z,xz,(tailRead z y).mpr ⟨stageMap.1.1.output_mem_of_pairMember xz,zy⟩⟩
  obtain_dep ⟨η,V,Qs',Gs',H',As',L',hη,nextRun,pre,tip,aTip,read⟩ := h.append_l CM wf hw next βΩ higher incoming
  obtain_dep ⟨r,tag,rT⟩ := ord.refl k hk.predecessor_mem
  obtain_dep ⟨e,re⟩ := (h.common_keys.2 r).mp rT
  have ke : It_map_d L k k e := ⟨r,tag,re⟩
  have idcomp : It_comp_d e j j := by
    refine ⟨inj.1.1.1,fun x y => ⟨?_,?_⟩⟩
    · intro xy
      obtain_dep ⟨l,lw,Y,iY,xY⟩ := (old.union x).mp (inj.1.input_mem_of_pairMember xy)
      obtain_dep ⟨Q,iq⟩ := (h.models.2 l).mp lw
      obtain_dep ⟨G,ig⟩ := (h.arrows.2 l).mp lw
      obtain_dep ⟨c,Y₀,R,iy₀,kc,src⟩ := atLast l Q iq
      have eq := old.models.1.2 l Y Y₀ iY iy₀
      have d := h.diagram l Q G iq ig
      obtain_dep ⟨s,ks⟩ := d.map_l Z (ord.refl k hk.predecessor_mem)
      obtain_dep ⟨z,_,xz⟩ := (d.elementary k k s c Y₀ R c Y₀ R ks kc kc src.1 src.1).1.1.2.2 x (eq ▸ xY)
      have xx := (d.identity k s ks x z xz).symm ▸ xz
      exact ⟨x,((restrict iq ig ke ks kc src.1 x x).mp xx).2,xy⟩
    · rintro ⟨z,xz,zy⟩
      exact (h.diagonal k e ke x z xz).symm ▸ zy
  exact_pack ⟨η,V,Qs',Gs',H',As',L',β,b,F',N',J',X',j,W,hη,nextRun,pre,next,tip,aTip,
    (read k j hk.predecessor_mem).mpr ((edges k j).mpr ⟨e,ke,idcomp⟩),inj,less,aW,avoid,seed⟩

end YesMetaZFC.SetTheory.Pmax
