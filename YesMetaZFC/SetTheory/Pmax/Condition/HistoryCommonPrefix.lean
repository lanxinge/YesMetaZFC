import YesMetaZFC.SetTheory.Pmax.Condition.HistoryFilterCompare
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorUnique
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimitUnique

/-! # 同末高度与同末参数的两份传递历史逐行相同 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Co_history_stage_same_d (i Q Q' G G' H H' : M.Domain) : Prop where
  model : ∀ c, Rd_entry_d i c Q ↔ Rd_entry_d i c Q'
  arrows : ∀ k, (k = i ∨ M.mem k i) → ∀ f, It_map_d G k i f ↔ It_map_d G' k i f
  filter : ∀ U, Rd_entry_d i U H ↔ Rd_entry_d i U H'

/-- 用共同末规范族排除任一共同阶段成为历史的首处分歧。 -/
theorem co_history_common_prefix_l
    {ω Ω z p P₀ α α' T T' Q Q' G G' H H' l l' d E V d' E' V' j j' κ₁ b : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (root : Co_row_d Z ω P.c P.D P.R P.k.val P.J.val P₀)
    (a : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T Q G H)
    (a' : Co_trans_history_d Z ω z P.c P.k.val P.J.val α' T' Q' G' H')
    (last : M.SuccessorOf α l) (last' : M.SuccessorOf α' l')
    (ld : Rd_entry_d l d Q) (ld' : Rd_entry_d l' d' Q')
    (end₀ : Smem_d I d E V) (end₁ : Smem_d I d' E' V') (te₀ : M.TransitiveSet E) (te₁ : M.TransitiveSet E')
    (zj : It_map_d G z l j) (zj' : It_map_d G' z l' j')
    (kk : Rd_entry_d P.k.val κ₁ j) (kk' : Rd_entry_d P.k.val κ₁ j')
    (ab : Rd_entry_d P.a.val b j) (ab' : Rd_entry_d P.a.val b j') :
    ∀ i, M.mem i α → M.mem i α' → Co_history_stage_same_d i Q Q' G G' H H' := by
  let kp := ZF.modelsKP Z
  have lm := a.diagram.elementary z l j P.c P.D P.R d E V zj a.first ld root.model.1 end₀.1
  have rm := a'.diagram.elementary z l' j' P.c P.D P.R d' E' V' zj' a'.first ld' root.model.1 end₁.1
  obtain_dep ⟨x,F,wx,norm⟩ := P.ad_norm_l Z wf hw
  obtain_dep ⟨Z₀,_,fZ⟩ := lm.1.1.2.2 F.val F.property
  obtain_dep ⟨Z₁,_,fZ'⟩ := rm.1.1.2.2 F.val F.property
  have eqZ := P.ad_end_agree_l Z wf hw end₀ end₁ te₀ te₁ lm rm kk kk' ab ab' wx norm fZ fZ'
  subst Z₁
  have below {α l i : M.Domain} (h : M.SuccessorOf α l) (hi : M.mem i α) : i = l ∨ M.mem i l :=
    ((h i).mp hi).elim (fun h => .inr h) (fun h => .inl (Z.1.eq_of_same_members i l h))
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro iα iα'
    have oi := a.diagram.order.ordinal.mem iα
    obtain_dep ⟨c,C,R,ic,trC,m⟩ := a.rows i iα
    obtain_dep ⟨c',C',R',ic',trC',m'⟩ := a'.rows i iα'
    have assemble (eq : c = c')
        (strict : ∀ k, M.mem k i → ∀ f g, It_map_d G k i f → It_map_d G' k i g → f = g)
        (filters : ∀ U, Rd_entry_d i U H ↔ Rd_entry_d i U H') :
        Co_history_stage_same_d i Q Q' G G' H H' := by
      subst c'
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I m.1 m'.1
      have same {k f g} (ki : k = i ∨ M.mem k i) (f₀ : It_map_d G k i f) (f₁ : It_map_d G' k i g) : f = g := by
        rcases ki with rfl | h
        · have f := (a.diagram.elementary k k f c C R c C R f₀ ic ic m.1 m.1).1.1
          have g := (a'.diagram.elementary k k g c C R c C R f₁ ic' ic' m'.1 m'.1).1.1
          apply (fn0_of_function_l kp f).ext_l Z.1 (fn0_of_function_l kp g)
          intro q qC
          obtain_dep ⟨r,_,qr⟩ := f.2.2 q qC
          obtain_dep ⟨s,_,qs⟩ := g.2.2 q qC
          exact ⟨q,(a.diagram.identity k _ f₀ q r qr).symm ▸ qr,
            (a'.diagram.identity k _ f₁ q s qs).symm ▸ qs⟩
        · exact strict k h f g f₀ f₁
      refine ⟨fun d => ⟨fun id => ?_,fun id => ?_⟩,fun k ki f => ⟨?_,?_⟩,filters⟩
      · exact a.diagram.model_function.2 i d c id ic ▸ ic'
      · exact a'.diagram.model_function.2 i d c id ic' ▸ ic
      · intro lf
        obtain_dep ⟨g,rg⟩ := a'.leg_l Z iα' ki
        exact (same ki lf rg).symm ▸ rg
      · intro rg
        obtain_dep ⟨g,lf⟩ := a.leg_l Z iα ki
        exact same ki lf rg ▸ lf
    rcases oi.classify Z.1 with empty | ⟨s,_,succ⟩ | lim
    · have iz := Z.1.eq_of_same_members i z fun x => iff_of_false (empty x) (zero x)
      subst i
      have cd := (a.diagram.model_function.2 z c P.c ic a.first).trans
        (a'.diagram.model_function.2 z c' P.c ic' a'.first).symm
      apply assemble cd (fun _ h => (empty _ h).elim)
      exact fun U => iff_of_false (fun h => (a.filter_index _ _ h).2.elim fun s hs => empty s hs.predecessor_mem)
        (fun h => (a'.filter_index _ _ h).2.elim fun s hs => empty s hs.predecessor_mem)
    · have si := succ.predecessor_mem
      have sα := a.diagram.order.ordinal.transitive i iα s si
      have sα' := a'.diagram.order.ordinal.transitive i iα' s si
      have earlier := ih s si sα sα'
      obtain_dep ⟨e,A,S,se,trA,mid⟩ := a.rows s sα
      have se' := (earlier.model e).mp se
      obtain_dep ⟨r,zr⟩ := a.root_leg_l Z zero sα
      have zs := a.diagram.order.forward _ _ (a.diagram.map_bound_l Z zr)
      have zr' := (earlier.arrows z zs r).mp zr
      have rp := a.diagram.elementary z s r P.c P.D P.R e A S zr a.first se root.model.1 mid.1
      obtain_dep ⟨ν,J',_,kν,jJ,_,inter⟩ := root.image_l Z hw trA mid rp
      obtain_dep ⟨y,_,ay⟩ := rp.1.1.2.2 P.a.val P.a.property
      obtain_dep ⟨A₀,_,fA⟩ := rp.1.1.2.2 F.val F.property
      obtain_dep ⟨wA,xA,sep,nw,height,ma,sub,sux,read⟩ := P.ad_code_row_l Z hw mid trA rp kν ay wx norm fA
      obtain_dep ⟨f,sf⟩ := a.leg_l Z iα (.inr si)
      obtain_dep ⟨g,sg⟩ := a'.leg_l Z iα' (.inr si)
      obtain_dep ⟨U,iU,step⟩ := a.steps.2 i s iα succ
      obtain_dep ⟨U',iU',step'⟩ := a'.steps.2 i s iα' succ
      have s₀ := step r ν J' e A S c C R f zr kν jJ se mid.1 ic m.1 sf
      have s₁ := step' r ν J' e A S c' C' R' g zr' kν jJ se' mid.1 ic' m'.1 sg
      have il := below last iα
      have il' := below last' iα'
      have sl : s = l ∨ M.mem s l := .inr (il.elim (fun e => e ▸ si)
        (fun h => (a.diagram.order.ordinal.mem last.predecessor_mem).transitive i h s si))
      have sl' : s = l' ∨ M.mem s l' := .inr (il'.elim (fun e => e ▸ si)
        (fun h => (a'.diagram.order.ordinal.mem last'.predecessor_mem).transitive i h s si))
      obtain_dep ⟨t,it⟩ := a.leg_l Z last.predecessor_mem il
      obtain_dep ⟨t',it'⟩ := a'.leg_l Z last'.predecessor_mem il'
      obtain_dep ⟨u,su⟩ := a.leg_l Z last.predecessor_mem sl
      obtain_dep ⟨u',su'⟩ := a'.leg_l Z last'.predecessor_mem sl'
      have t₀ := a.diagram.elementary i l t c C R d E V it ic ld m.1 end₀.1
      have t₁ := a'.diagram.elementary i l' t' c' C' R' d' E' V' it' ic' ld' m'.1 end₁.1
      have u₀ := a.diagram.elementary s l u e A S d E V su se ld mid.1 end₀.1
      have u₁ := a'.diagram.elementary s l' u' e A S d' E' V' su' se' ld' mid.1 end₁.1
      have c₀ := a.compose_l Z sf it su se ic ld mid.1 m.1 end₀.1
      have c₁ := a'.compose_l Z sg it' su' se' ic' ld' mid.1 m'.1 end₁.1
      have fix₀ := (a.tail_critical_l Z wf hw zero root inter zr kν ic ld m trC end₀ il last.predecessor_mem
        sf it zj ⟨U,s₀⟩).1
      have fix₁ := (a'.tail_critical_l Z wf hw zero root inter zr' kν ic' ld' m' trC' end₁ il' last'.predecessor_mem
        sg it' zj' ⟨U',s₁⟩).1
      obtain_dep ⟨q,_,aq⟩ := u₀.1.1.2.2 A₀ (rp.1.1.output_mem_of_pairMember fA)
      obtain_dep ⟨q',_,aq'⟩ := u₁.1.1.2.2 A₀ (rp.1.1.output_mem_of_pairMember fA)
      have qZ := lm.1.1.1.2 F.val q Z₀ (a.diagram.comp z s l r u j zr su zj F.val A₀ q fA aq) fZ
      have qZ' := rm.1.1.1.2 F.val q' Z₀ (a'.diagram.comp z s l' r u' j' zr' su' zj' F.val A₀ q' fA aq') fZ'
      have UU := co_history_filter_agree_l Z wf hw inter wA sep nw height ma sub sux read
        m trC m' trC' s₀ s₁ end₀ end₁ te₀ te₁ t₀ t₁ fix₀ fix₁ c₀ c₁ (qZ ▸ aq) (qZ' ▸ aq')
      subst U'
      obtain_dep ⟨_,ce,_,fe⟩ := il_succ_transitive_unique_l Z hw mid.1 inter.kappa_mem inter.kp
        inter.theory inter.uniform m trC m' trC' s₀ s₁
      subst g
      refine assemble ce ?_ (fun W => ⟨fun iW => a.steps.1.2 i W U iW iU ▸ iU',
        fun iW => a'.steps.1.2 i W U iW iU' ▸ iU⟩)
      intro k ki h h' kh kh'
      have ks : k = s ∨ M.mem k s := below succ ki
      obtain_dep ⟨v,kv⟩ := a.leg_l Z sα ks
      have kv' := (earlier.arrows k ks v).mp kv
      obtain_dep ⟨o,B,L,ko,_,mo⟩ := a.rows k (a.diagram.order.ordinal.transitive i iα k ki)
      have ko' := ((ih k ki (a.diagram.order.ordinal.transitive i iα k ki)
        (a'.diagram.order.ordinal.transitive i iα' k ki)).model o).mp ko
      exact It_comp_d.unique_l Z.1 (a.compose_l Z kv sf kh ko se ic mo.1 mid.1 m.1)
        (a'.compose_l Z kv' sg kh' ko' se' ic' mo.1 mid.1 m'.1)
    · obtain_dep ⟨_,ce,_,ar⟩ := il_limit_transitive_unique_l Z wf hw a.diagram a'.diagram a.linear a'.linear a.limits a'.limits
        (fun _ _ h => (a.model_l Z h).imp fun _ h => h.imp fun _ h => h.2)
        lim iα iα' ic ic' m m' trC trC'
        (fun k ki e => ((ih k ki (a.diagram.order.ordinal.transitive i iα k ki)
          (a'.diagram.order.ordinal.transitive i iα' k ki)).model e).mp)
        (fun k j ji kj f => ((ih j ji (a.diagram.order.ordinal.transitive i iα j ji)
          (a'.diagram.order.ordinal.transitive i iα' j ji)).arrows k kj f).mp)
      have no {p} (s : M.SuccessorOf i p) : False := by
        obtain_dep ⟨q,qi,pq⟩ := lim.2.2 p s.predecessor_mem
        rcases (s q).mp qi with qp | eq
        · exact KP.mem_irrefl_d kp p ((lim.1.mem s.predecessor_mem).transitive q qp p pq)
        · exact KP.mem_irrefl_d kp p (Z.1.eq_of_same_members q p eq ▸ pq)
      exact assemble ce ar (fun U => iff_of_false (fun h => (a.filter_index i U h).2.elim fun _ hs => no hs)
        (fun h => (a'.filter_index i U h).2.elim fun _ hs => no hs))

end YesMetaZFC.SetTheory.Pmax
