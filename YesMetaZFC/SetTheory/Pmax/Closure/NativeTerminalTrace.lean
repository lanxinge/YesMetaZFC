import YesMetaZFC.SetTheory.Pmax.Closure.NativeTerminal
import YesMetaZFC.SetTheory.Pmax.Closure.ScheduledTapeTerminalNS

/-! # 同一条件内的全长种子检验及原理想迹 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal Ideal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 正性、补俱乐部和理想闭包均在原条件中检验，末端的成员真值沿同一列的两次交换读取。 -/
theorem Cl_native_terminal_d.ideal_trace_l {ω Ω z q : M.Domain} {P : Co_pmax_condition_d Z ω Ω z q}
    {ω₀ z₀ E S F T Qs Gs H As L U C D B b A N J V A₀ : W[P.src,P.R].Domain}
    (h : Cl_native_terminal_d CM P ω₀ z₀ E F T Qs Gs H As L U C D B b A N J V)
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F P.k)
    (prod : W[P.src,P.R].IsCartesianProduct (kp_pair_l P.kpD) A₀ P.k ω₀)
    (sched : W[P.src,P.R].IsDomainOf (kp_pair_l P.kpD) A₀ S)
    (positive : ∀ p A, Rd_entry_d p A S → Id_pos_d P.k P.J A)
    {l Y JY : W[P.src,P.R].Domain} (ly : Rd_entry_d l Y N) (lj : Rd_entry_d l JY J) :
    Co_ns_trace0_d JY Y P.J := by
  classical
  let W := W[P.src,P.R]
  let k := P.kpD
  let e : W.Domain → M.Domain := Subtype.val
  let ι := kp_pair_l k
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  have mem {a b : W.Domain} : M.mem (e a) (e b) ↔ W.mem a b := image_member_l e ei full
  have sub {a b : W.Domain} : M.MemberSubset (e a) (e b) ↔ W.MemberSubset a b :=
    image_subset_iff_l e ei full
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  have smImage {c X R : W.Domain} (sm : Smem_d ι c X R) := image_smem_l e ei full k K sm
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber ι P.k ω₀ := eq.symm ▸ P.height
  have lim := co_hartogs_omega_limit_l k wo ht
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have roots₀ : ∀ i p, Rd_entry_d i p (e E) → Nonempty (Co_pmax_condition_d Z (e ω₀) Ω (e z₀) p) :=
    fun i p ip => by simpa only [e,wω,zz] using roots i p ip
  let v := cl_stage_run_native_view_l k h.native
  have lw : W.mem l ω₀ := mem.mp ((h.core.models.2 (e l)).mpr ⟨e Y,(rd l Y N).mp ly⟩)
  obtain_dep ⟨Q,lq⟩ := (v.models.2 l).mp lw
  obtain_dep ⟨G,lg⟩ := (v.arrows.2 l).mp lw
  obtain_dep ⟨rC,lr⟩ := (h.native_cones.domain l).mp lw
  obtain_dep ⟨z,tag,_,dst,cone⟩ := h.native_cones.row l rC Q G lr lq lg
  obtain_dep ⟨z',tag',ye,_,_⟩ := h.incoming.fans l Q G rC Y lq lg lr ly
  have ye : z 1 = Y := (congrFun (rt_tuple_inj_l tag tag') 1).trans ye
  have dstY : Smem_d ι (z 0) Y (z 2) := ye ▸ dst
  have coneY : It_cone_d ι ω₀ P.k Q G (z 0) Y (z 2) (z 3) := ye ▸ cone
  obtain_dep ⟨za,tagA,_,_,ca⟩ := h.cones.row (e l) (e rC) (e Q) (e G)
    ((rd l rC C).mp lr) ((rd l Q Qs).mp lq) ((rd l G Gs).mp lg)
  have eqz := rt_tuple_inj_l tagA ((cl_tuple_image_l K.1 k.1 e ei full).mp tag)
  have amb : It_cone_d I (e ω₀) (e P.k) (e Q) (e G) (e (z 0)) (e Y) (e (z 2)) (e (z 3)) := by
    subst za
    exact congrArg e ye ▸ ca
  obtain_dep ⟨_,_,_,last,_⟩ := h.core.theory (e l) (e Y) (e JY) ((rd l Y N).mp ly) ((rd l JY J).mp lj)
  let d := v.diagram l Q G lq lg
  have same {t i f g : W.Domain} (tf : It_map_d L t i f) (tg : It_map_d L t i g) : f = g := by
    obtain_dep ⟨p,pt,pf⟩ := tf
    obtain_dep ⟨u,ut,ug⟩ := tg
    exact v.common_keys.1.2 p f g pf (kpair_unique_l W k.1 ut pt ▸ ug)
  have stage (t : W.Domain) (ht : W.mem t P.k) :
      ∃ (s r : W.Domain) (v₀ : Fin 7 → W.Domain) (u : Fin 4 → W.Domain) (w : Fin 6 → W.Domain)
          (j f c X R U : W.Domain),
        Rd_entry_d t r F ∧ Cl_tape_slots_d r s v₀ u w ∧
        Rd_entry_d t (w 0) H ∧ Fn0_d ω₀ (w 5) (u 2) ∧
        (∀ x, W.mem x (w 5) → ∃ n, W.mem n ω₀ ∧ Rd_entry_d n x (u 2)) ∧
        W.MemberSubset X (w 5) ∧
        Rd_entry_d t f (z 3) ∧ Rd_entry_d t c Q ∧ Smem_d ι c X R ∧ M.TransitiveSet (e X) ∧
        W.mem (w 0) X ∧ W.mem U X ∧ Rd_entry_d l U (w 4) ∧
        Rd_entry_d (w 0) P.k f ∧ Rd_entry_d U JY f ∧
        (∀ x, W.mem x (w 0) → Rd_entry_d x x f) ∧
        ∀ A, W.mem A X → ∀ l' U', Rd_entry_d l' U' (w 4) → W.mem A U' → W.mem A U := by
    obtain_dep ⟨r,tr⟩ := (tape.1.2.2 t).mp ht
    obtain_dep ⟨_,s,_,v₀,u,w,slots,_,_⟩ := cl_tape_next_read_l k tape tr
    obtain_dep ⟨rows,tδ,ta,en,onto,charts⟩ := cl_tape_stage_native_l k h.native tape tr slots
      (h.preserve t r s tr v₀ u w slots).1
    obtain_dep ⟨c,X,R,lX,tc,sm⟩ := charts l Q lq
    obtain_dep ⟨j,tj⟩ := (h.incoming.common.2 t).mp ht
    obtain_dep ⟨f,tf⟩ := (coneY.domain t).mp ht
    obtain_dep ⟨jd,_,fix⟩ := h.incoming.marks t j (w 0) (w 1) tj tδ ta
    have rest := (h.incoming.restrict t j l Q G rC Y c X R z tj lq lg lr ly tag tc sm.1).2 f tf
    obtain_dep ⟨_,_,_,_,_,domain,_,_,union⟩ := rows.1
    obtain_dep ⟨U,lU⟩ := (domain l).mp lw
    have old := (cl_countable_rows_iff_l CM wf nw roots₀).mp (cl_countable_rows_image_l K k e ei full rows)
    obtain_dep ⟨_,_,_,row,_⟩ := old.theory (e l) (e X) (e U) ((rd l X (w 3)).mp lX) ((rd l U (w 4)).mp lU)
    have oldCrit := mem.mp row.kappa_mem
    have oldIdeal := mem.mp row.ideal_mem
    have move := (h.move t j (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) tj rows tδ ta charts).2 l U JY lU lj
    refine_pack ⟨s,r,v₀,u,w,j,f,c,X,R,U,tr,slots,tδ,en,onto,fun x hx => (union x).mpr ⟨l,lw,X,lX,hx⟩,
      tf,tc,sm,row.transitive,oldCrit,oldIdeal,lU,(rest _ _).mpr ⟨oldCrit,jd⟩,(rest _ _).mpr ⟨oldIdeal,move⟩,
      (fun x hx => (rest _ _).mpr ⟨mem.mp (row.transitive _ row.kappa_mem _ (mem.mpr hx)),fix x hx⟩),?_⟩
    intro A aX l' U' lu aU
    exact mem.mp ((cl_row_ideal_reflect_l CM nw old.toCl_row_core_d ((rd l X (w 3)).mp lX)
      ((rd l U (w 4)).mp lU) (mem.mpr aX)).mp ⟨e l',e U',(rd l' U' (w 4)).mp lu,mem.mpr aU⟩)
  have move {t i f g c X R c' X' R' a b : W.Domain} (it : W.mem t i) (hi : W.mem i P.k)
      (tf : Rd_entry_d t f (z 3)) (ig : Rd_entry_d i g (z 3))
      (tc : Rd_entry_d t c Q) (ic : Rd_entry_d i c' Q)
      (src : Smem_d ι c X R) (dst : Smem_d ι c' X' R') (ab : Rd_entry_d a b f) :
      ∃ p a', It_map_d L t i p ∧ Rd_entry_d a a' p ∧ W.mem a' X' ∧ Rd_entry_d a' b g := by
    obtain_dep ⟨q,tag,tq⟩ := v.linear t i hi it
    obtain_dep ⟨j,jq⟩ := (d.map_domain q).mp tq
    have edge : It_map_d G t i j := ⟨q,tag,jq⟩
    have em := d.elementary t i j c X R c' X' R' edge tc ic src.1 dst.1
    have lf := coneY.elementary t f c X R tf tc src.1
    have mg := coneY.elementary i g c' X' R' ig ic dst.1
    obtain_dep ⟨a',aX,aa⟩ := em.1.1.2.2 a (lf.1.1.input_mem_of_pairMember ab)
    obtain_dep ⟨b',_,ab'⟩ := mg.1.1.2.2 a' aX
    have eq := lf.1.1.1.2 a b' b (coneY.commute t i j f g edge tf ig a a' b' aa ab') ab
    obtain_dep ⟨p,tp,read⟩ := v.common l l Q G Q G lq lg lq lg t i j j edge edge
    exact_pack ⟨p,a',tp,((read c X R c X R tc tc src.1 src.1).1 _ _ |>.mp aa).2,aX,eq ▸ ab'⟩
  have element {t f c X R : W.Domain} (tf : Rd_entry_d t f (z 3)) (tc : Rd_entry_d t c Q)
      (src : Smem_d ι c X R) :
      Smap_d I (e ω₀) (e c) (e (z 0)) (e X) (e Y) (e f) :=
    amb.elementary (e t) (e f) (e c) (e X) (e R) ((rd t f (z 3)).mp tf) ((rd t c Q).mp tc)
      (smImage src).1
  have test {i f c X R A B₀ : W.Domain} (if' : Rd_entry_d i f (z 3)) (ic : Rd_entry_d i c Q)
      (src : Smem_d ι c X R) (ab : Rd_entry_d A B₀ f) (bSub : W.MemberSubset B₀ P.k)
      {t δ : W.Domain} (it : W.mem i t) (tδ : Rd_entry_d t δ H) :
      (W.mem B₀ JY → ¬ W.mem δ B₀) ∧
      (∀ {r s : W.Domain} {v₀ : Fin 7 → W.Domain} {u : Fin 4 → W.Domain} {w : Fin 6 → W.Domain}
        {n p D : W.Domain}, Rd_entry_d i r F → Cl_tape_slots_d r s v₀ u w → Rd_entry_d n A (u 2) →
        KPair_d W p i n → Rd_entry_d p D S → W.mem δ D → ¬ W.mem B₀ JY → W.mem δ B₀) := by
    have tt := (v.heights.2 t).mpr ⟨δ,tδ⟩
    obtain_dep ⟨s,r,v₀,u,w,j,f₁,c₁,X₁,R₁,U₁,tr,slots,tδ₀,_,_,lift₁,tf₁,tc₁,src₁,tr₁,δX,U₁X,lU₁,
      f₁δ,uJ,_,reflect⟩ := stage t tt
    have eq := v.heights.1.2 t (w 0) δ tδ₀ tδ
    obtain_dep ⟨p,A₁,ip,aa,A₁X,aB⟩ := move it tt if' tf₁ ic tc₁ src src₁ ab
    have em₁ := element tf₁ tc₁ src₁
    have aU : W.mem A₁ U₁ ↔ W.mem B₀ JY :=
      mem.symm.trans ((em₁.member_l I Z nw (smImage src₁) (smImage dstY) ((rd A₁ B₀ f₁).mp aB)
        ((rd U₁ JY f₁).mp uJ)).trans mem)
    have aSub : W.MemberSubset A₁ (w 0) :=
      sub.mp ((em₁.subset_l Z nw tr₁ last.transitive (smImage src₁) (smImage dstY)
        ((rd A₁ B₀ f₁).mp aB) ((rd (w 0) P.k f₁).mp f₁δ)).mpr (sub.mpr bSub))
    obtain_dep ⟨η,g,U,ηκ,succ,tη,avoid,req,seed⟩ :=
      cl_tape_successor_seed_l k lim tape d.order v.common_keys.2
        (fun i r s ir v₀ u w slots => (h.preserve i r s ir v₀ u w slots).1) tr slots
    obtain_dep ⟨_,_,_,_,w₂,_,f₂,c₂,X₂,R₂,U₂,_,_,ηδ,_,_,_,ηf,ηc,src₂,_,_,_,_,_,_,fix₂,_⟩ := stage η ηκ
    obtain_dep ⟨g',A₂,tg,aa',_,a₂B⟩ := move succ.predecessor_mem ηκ tf₁ ηf tc₁ ηc src₁ src₂ aB
    have aSeed := seed A₁ A₂ (lift₁ A₁ A₁X) aSub (same tg tη ▸ aa')
    have δ₂ : Rd_entry_d (w 0) (w 0) f₂ := fix₂ (w 0) (v.strict t η (w 0) (w₂ 0) succ.predecessor_mem tδ₀ ηδ)
    have em₂ := element ηf ηc src₂
    have seedRead : W.mem δ B₀ ↔ W.mem A₁ U := eq ▸
      (mem.symm.trans ((em₂.member_l I Z nw (smImage src₂) (smImage dstY)
        ((rd (w 0) (w 0) f₂).mp δ₂) ((rd A₂ B₀ f₂).mp a₂B)).symm.trans (mem.trans aSeed)))
    refine ⟨fun hB hδ => avoid l U₁ lU₁ A₁ (aU.mpr hB) (seedRead.mp hδ),?_⟩
    intro r' s' v' u' w' n q D ir slot nA qtag qD δD hB
    exact seedRead.mpr (req A₁ ⟨lift₁ A₁ A₁X,aSub,fun l' U' lu au => hB (aU.mp (reflect A₁ A₁X l' U' lu au)),
      i,n,q,D,r',s',A,p,qtag,qD,eq.symm ▸ δD,ir,v',u',w',slot,nA,ip,aa⟩)
  obtain ⟨C₀,cut⟩ := KP.difference_exists_d k B P.k
  have small : Id_bounded_d P.k P.J := fun i hi => mem.mp (P.bounded (e i) (mem.mpr hi))
  have cJ := cl_club_complement_ideal_l k lim P.ideal.1 small P.normal h.club cut
  have exceptions {i a : W.Domain} (ia : Rd_entry_d i a H) :
      ∃ U₀, W.mem U₀ P.J ∧ ∀ b, W.mem b P.k → ¬ W.mem b U₀ → ∃ t, W.mem i t ∧ Rd_entry_d t b H := by
    have aκ := v.small i a ia
    obtain_dep ⟨β,βκ,aβ⟩ := lim.2.2 a aκ
    obtain_dep ⟨U₀,uJ,spec⟩ := P.ideal.1.2.2.2 C₀ β cJ (small β βκ)
    refine ⟨U₀,uJ,fun b bκ no => ?_⟩
    have bC : W.mem b B := Classical.byContradiction fun nc =>
      no ((spec b).mpr (.inl ((cut b).mpr ⟨bκ,nc⟩)))
    obtain_dep ⟨t,tb⟩ := (h.range b).mp bC
    have ab : W.mem a b := by
      rcases lim.1.wellOrder.linear.compare a aκ b bκ with eq | ab | ba
      · exact (no ((spec b).mpr (.inr (k.1.eq_of_same_members a b eq ▸ aβ)))).elim
      · exact ab
      · exact (no ((spec b).mpr (.inr ((lim.1.mem βκ).transitive a aβ b ba)))).elim
    have iκ := (v.heights.2 i).mpr ⟨a,ia⟩
    have tκ := (v.heights.2 t).mpr ⟨b,tb⟩
    refine ⟨t,?_,tb⟩
    rcases lim.1.wellOrder.linear.compare i iκ t tκ with eq | it | ti
    · have eq := k.1.eq_of_same_members i t eq
      exact (KP.mem_irrefl_d k b (v.heights.1.2 t a b (eq ▸ ia) tb ▸ ab)).elim
    · exact it
    · exact (KP.mem_irrefl_d k a ((lim.1.mem aκ).transitive b (v.strict t i b a ti tb ia) a ab)).elim
  apply co_ns_trace0_iff_l.mpr
  intro B₀
  constructor
  · intro bl
    have bY := mem.mp (last.transitive _ last.ideal_mem _ (mem.mpr bl))
    have bSub : W.MemberSubset B₀ P.k := sub.mp (fun x xb => by
      have bx := last.transitive _ (mem.mpr bY) x xb
      have bL := (last.model.2 (e B₀) (e JY)).mpr ⟨mem.mpr bY,last.ideal_mem,mem.mpr bl⟩
      exact ((last.model.2 x (e P.k)).mp (last.ideal.1.1 ⟨e B₀,mem.mpr bY⟩ bL
        ⟨x,bx⟩ ((last.model.2 x (e B₀)).mpr ⟨bx,mem.mpr bY,xb⟩))).2.2)
    obtain_dep ⟨i,f,A,if',AB⟩ := coneY.cover B₀ bY
    obtain_dep ⟨_,_,_,_,w,_,g,c,X,R,U,_,_,iδ,_,_,_,ig,ic,src,_,_,_,_,_,_,_,_⟩ :=
      stage i ((coneY.domain i).mpr ⟨f,if'⟩)
    have eq := coneY.function.2 i g f ig if'
    obtain_dep ⟨D,dJ,tail⟩ := exceptions iδ
    refine ⟨bY,P.ideal.1.2.2.1 D B₀ dJ (fun β βB => Classical.byContradiction fun no => ?_)⟩
    obtain_dep ⟨t,it,tβ⟩ := tail β (bSub β βB) no
    exact (test (eq ▸ ig) ic src AB bSub it tβ).1 bl βB
  · rintro ⟨bY,bJ⟩
    apply Classical.byContradiction
    intro no
    have bSub := P.ideal.1.1 B₀ bJ
    obtain_dep ⟨i,f,A,if',AB⟩ := coneY.cover B₀ bY
    have ii := (coneY.domain i).mpr ⟨f,if'⟩
    obtain_dep ⟨s,r,v₀,u,w,_,g,c,X,R,U,ir,slots,iδ,en,onto,into,ig,ic,src,_,_,_,_,_,_,_,_⟩ := stage i ii
    have eq := coneY.function.2 i g f ig if'
    have ax := (coneY.elementary i f c X R if' ic src.1).1.1.input_mem_of_pairMember AB
    obtain_dep ⟨n,nω,nA⟩ := onto A (into A ax)
    obtain_dep ⟨p,tag⟩ := ι.total i n
    obtain ⟨W₀,pw⟩ := (sched p).mp ((prod p).mpr ⟨i,ii,n,nω,tag⟩)
    have pos := positive p W₀ pw
    obtain_dep ⟨D,dJ,tail⟩ := exceptions iδ
    obtain_dep ⟨B',b'J,both⟩ := P.ideal.1.2.2.2 B₀ D bJ dJ
    apply pos.2 (P.ideal.1.2.2.1 B' W₀ b'J _)
    intro β βW
    by_cases hD : W.mem β D
    · exact (both β).mpr (.inr hD)
    · obtain_dep ⟨t,it,tβ⟩ := tail β (pos.1 β βW) hD
      exact (both β).mpr (.inl ((test (eq ▸ ig) ic src AB bSub it tβ).2 ir slots nA tag pw βW no))

end YesMetaZFC.SetTheory.Pmax
