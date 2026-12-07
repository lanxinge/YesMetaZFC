import YesMetaZFC.SetTheory.Pmax.Condition.RowParameters
import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorIdentityClass
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory

/-! # 实际传递迭代尾部固定原临界点以下的序数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 后继利用实际恒等类，极限利用实际原腿的满覆盖。
    故任意尾箭头固定其起始行临界序数以下的所有序数。 -/
theorem co_history_tail_fixed_l
    {ω α T Q G z c X R κ J P H s a A S q η : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (trRows : ∀ i c, Rd_entry_d i c Q → ∃ X R, M.TransitiveSet X ∧ Smem_d I c X R)
    (root : Co_row_d Z ω c X R κ J P) (zc : Rd_entry_d z c Q)
    (sa : Rd_entry_d s a Q) (start : Smem_d I a A S) (trA : M.TransitiveSet A)
    (zs : It_map_d G z s q) (kη : Rd_entry_d κ η q) :
    ∀ j, M.mem j α → (s = j ∨ M.mem s j) → ∀ f, It_map_d G s j f →
      ∀ x, M.mem x η → Rd_entry_d x x f := by
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have mapS := diag.elementary z s q c X R a A S zs zc sa root.model.1 start.1
  have ηA := mapS.1.1.output_mem_of_pairMember kη
  have oη := Smap_d.ordinal_l Z hw root.transitive trA root.model start mapS kη root.limit.1
  have point {i : M.Domain} (hi : M.mem i α) :
      ∃ d Y U, Rd_entry_d i d Q ∧ M.TransitiveSet Y ∧ Smem_d I d Y U := by
    obtain_dep ⟨d,di⟩ := (diag.model_domain i).mp hi
    obtain_dep ⟨Y,U,tr,m⟩ := trRows i d di
    exact_pack ⟨d,Y,U,di,tr,m⟩
  have link {i j : M.Domain} (hj : M.mem j α) (ij : i = j ∨ M.mem i j) : ∃ f, It_map_d G i j f := by
    rcases ij with rfl | hi
    · exact diag.map_l Z (diag.order.refl i hj)
    · exact diag.map_l Z (linear i j hj hi)
  intro j
  induction j using wf.induction with
  | h j ih =>
    intro jα sj f sf β βη
    rcases sj with eq | sj
    · subst j
      have ff := diag.elementary s s f a A S a A S sf sa sa start.1 start.1
      obtain_dep ⟨β',_,b⟩ := ff.1.1.2.2 β (trA η ηA β βη)
      exact (diag.identity s f sf β β' b).symm ▸ b
    obtain_dep ⟨b,Y,V,jb,trY,dst⟩ := point jα
    have last := diag.elementary s j f a A S b Y V sf sa jb start.1 dst.1
    rcases (diag.order.ordinal.mem jα).classify Z.1 with empty | ⟨i,_,pred⟩ | lim
    · exact (empty s sj).elim
    · have ij := pred.predecessor_mem
      have iα := diag.order.ordinal.transitive j jα i ij
      have si : s = i ∨ M.mem s i := ((pred s).mp sj).elim (fun h => .inr h)
        (fun h => .inl (Z.1.eq_of_same_members s i h))
      obtain_dep ⟨d,C,D,id,trC,mid⟩ := point iα
      obtain_dep ⟨g,sg⟩ := link iα si
      obtain_dep ⟨l,il⟩ := diag.map_l Z (linear i j jα ij)
      obtain_dep ⟨r,zr⟩ := il_root_map_l Z diag linear zero zα iα
      have rootMap := diag.elementary z i r c X R d C D zr zc id root.model.1 mid.1
      obtain_dep ⟨h,J',P',kh,jj,_,row⟩ := root.image_l Z hw trC mid rootMap
      have gm := diag.elementary s i g a A S d C D sg sa id start.1 mid.1
      obtain_dep ⟨η',_,ee⟩ := gm.1.1.2.2 η ηA
      have kh' := diag.comp z s i q g r zs sg zr κ η η' kη ee
      have same := rootMap.1.1.1.2 κ η' h kh' kh
      have ηh : Rd_entry_d η h g := same ▸ ee
      have bb := ih i ij iα si g sg β βη
      have βh := (Smap_d.member_l I Z hw start mid gm bb ηh).mp βη
      obtain_dep ⟨U,_,st⟩ := steps.2 j i jα pred
      have sc := st r h J' d C D b Y V l zr kh jj id mid.1 jb dst.1 il
      have fix := (il_succ_critical_read_l Z hw mid dst trC trY row.kappa_mem row.ideal_mem row.kp
        row.theory row.uniform wf row.limit row.bounded row.normal sc).2.1
      exact diag.comp s i j g l f sg il sf β β β bb (fix β βh)
    · suffices fixed : ∀ β, M.mem β η → Rd_entry_d β β f by exact fixed β βη
      intro x
      induction x using wf.induction with
      | h x nx =>
        intro xη
        obtain_dep ⟨y,yY,xy⟩ := last.1.1.2.2 x (trA η ηA x xη)
        have e : x = y := Z.1.eq_of_same_members x y fun v => by
          constructor
          · intro vx
            have vη := oη.transitive x xη v vx
            exact (Smap_d.member_l I Z hw start dst last (nx v vx vη) xy).mp vx
          · intro vy
            obtain_dep ⟨i,ij,g,u,ig,uv⟩ := limits j b Y V jα lim jb dst.1 v (trY y yY v vy)
            have iα := diag.order.ordinal.transitive j jα i ij
            obtain_dep ⟨d,C,D,id,_,mid⟩ := point iα
            have gm := diag.elementary i j g d C D b Y V ig id jb mid.1 dst.1
            rcases (diag.order.ordinal.mem jα).wellOrder.linear.compare s sj i ij with eq | si | is
            · have e := Z.1.eq_of_same_members s i eq
              subst i
              have g_f := diag.map_unique_l Z ig sf
              subst g
              have ux := (Smap_d.member_l I Z hw start dst last uv xy).mpr vy
              exact last.1.1.1.2 u v u uv (nx u ux (oη.transitive x xη u ux)) ▸ ux
            · obtain_dep ⟨l,sl⟩ := link iα (.inr si)
              have xx := ih i ij iα (.inr si) l sl x xη
              have lm := diag.elementary s i l a A S d C D sl sa id start.1 mid.1
              obtain_dep ⟨y',_,xy'⟩ := gm.1.1.2.2 x (lm.1.1.output_mem_of_pairMember xx)
              have yy := diag.comp s i j l g f sl ig sf x x y' xx xy'
              have ey := last.1.1.1.2 x y' y yy xy
              have ux := (Smap_d.member_l I Z hw mid dst gm uv (ey ▸ xy')).mpr vy
              have uu := ih i ij iα (.inr si) l sl u (oη.transitive x xη u ux)
              have uf := diag.comp s i j l g f sl ig sf u u v uu uv
              exact last.1.1.1.2 u v u uf (nx u ux (oη.transitive x xη u ux)) ▸ ux
            · have sα := diag.order.ordinal.transitive j jα s sj
              obtain_dep ⟨l,il⟩ := diag.map_l Z (linear i s sα is)
              have lm := diag.elementary i s l d C D a A S il id sa mid.1 start.1
              obtain_dep ⟨u',_,uu'⟩ := lm.1.1.2.2 u (gm.1.1.input_mem_of_pairMember uv)
              obtain_dep ⟨v',_,uv'⟩ := last.1.1.2.2 u' (lm.1.1.output_mem_of_pairMember uu')
              have uv'' := diag.comp i s j l f g il sf ig u u' v' uu' uv'
              have ev := gm.1.1.1.2 u v' v uv'' uv
              have uf : Rd_entry_d u' v f := ev ▸ uv'
              have ux := (Smap_d.member_l I Z hw start dst last uf xy).mpr vy
              exact last.1.1.1.2 u' v u' uf (nx u' ux (oη.transitive x xη u' ux)) ▸ ux
        exact e.symm ▸ xy

end YesMetaZFC.SetTheory.Pmax
