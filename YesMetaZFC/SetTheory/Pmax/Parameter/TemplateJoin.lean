import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoinPrefix
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons

/-! # 同一个前缀图读取实际首项拼接后的原载荷 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

theorem kq_digit_iff_l {ω L N a b d : M.Domain} (prod : M.IsCartesianProduct I L ω ω)
    (digits : Npair_d I ω N) : Kq_pair_d L N a b d ↔ Np_d I N a b d := by
  obtain ⟨C,pc,fn⟩ := digits
  have eq := Z.1.eq_of_same_members C L fun u => (pc u).trans (prod u).symm
  subst C
  exact ⟨fun ⟨u,_,tag,ud⟩ => ⟨u,tag,ud⟩,
    fun ⟨u,tag,ud⟩ => ⟨u,fn.1.1.input_mem_of_pairMember ud,tag,ud⟩⟩

/-- 原尾列载荷及新首项的配对实数按同一有限位规则得到原拼接载荷。 -/
theorem kq_join_bit_cons_l {ω L J N o x y r s t z k : M.Domain}
    (hw : M.IsOmega ω)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (fy : Fn0_d ω ω y)
    (rp : Rp_d I N x y r) (cons : Cons_d I o y s t)
    (tail : Rs_pack_d I ω s x) (joined : Rs_pack_d I ω t z) (kw : M.mem k ω) :
    Kq_join_bit_d ω L J N o r k ↔ ∃ d, M.SuccessorOf d k ∧ Rd_entry_d k d z := by
  have ow₀ := hw.isOrdinal K
  have digit₀ a b d := kq_digit_iff_l Z (a := a) (b := b) (d := d) prod digits
  have coord (i a b : M.Domain) :
      (∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔ Rd_entry_d i a x ∧ Rd_entry_d i b y := by
    constructor
    · rintro ⟨d,_,ab,id⟩
      obtain ⟨a',b',ia,ib,ab'⟩ := (rp.2 i d).mp id
      obtain ⟨rfl,rfl⟩ := np_injective_l I digits ((digit₀ a b d).mp ab) ab'
      exact ⟨ia,ib⟩
    · rintro ⟨ia,ib⟩
      obtain ⟨d,dw,ab⟩ := np_total_l I digits (tail.1.1.bound_l ia).2 (fy.bound_l ib).2
      exact ⟨d,dw,(digit₀ a b d).mpr ab,(rp.2 i d).mpr ⟨a,b,ia,ib,ab⟩⟩
  have at_y i b : (∃ a, M.mem a ω ∧ ∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔
      Rd_entry_d i b y := by
    refine ⟨fun ⟨a,_,h⟩ => ((coord i a b).mp h).2,fun ib => ?_⟩
    obtain ⟨a,aw,ia⟩ := tail.1.1.2.1 i (fy.bound_l ib).1
    exact ⟨a,aw,(coord i a b).mpr ⟨ia,ib⟩⟩
  have at_x i a : (∃ b, M.mem b ω ∧ ∃ d, M.mem d ω ∧ Kq_pair_d L N a b d ∧ Rd_entry_d i d r) ↔
      Rd_entry_d i a x := by
    refine ⟨fun ⟨b,_,h⟩ => ((coord i a b).mp h).1,fun ia => ?_⟩
    obtain ⟨b,bw,ib⟩ := fy.2.1 i (tail.1.1.bound_l ia).1
    exact ⟨b,bw,(coord i a b).mpr ⟨ia,ib⟩⟩
  rw [joined.2 k]
  constructor
  · rintro ⟨i,iw,l,lw,il,choice⟩
    have ik := ((table i l k).mp il).2.2
    refine ⟨kw,i,iw,l,lw,ik,?_⟩
    rcases choice with head | rest
    · obtain ⟨e,j,jw,b,bw,a,aw,d,dw,jb,ab,jd⟩ := head
      exact ⟨y,j,b,(cons.2 i y).mpr (.inl ⟨e,rfl⟩),(at_y j b).mp ⟨a,aw,d,dw,ab,jd⟩,((table j b l).mp jb).2.2⟩
    · obtain ⟨p,pw,m,mw,a,aw,c,cw,d,dw,step,pm,sm,ac,md⟩ := rest
      obtain ⟨_,p',_,l',_,pm',cell⟩ := (tail.2 m).mp ⟨a,sm,(at_x m a).mp ⟨c,cw,d,dw,ac,md⟩⟩
      obtain ⟨ep,el⟩ := oc_pair_injective_l I Z ((table p l m).mp pm).2.2 pm'
      subst p' l'
      obtain ⟨b,j,d,pb,jd,h⟩ := cell
      exact ⟨b,j,d,(cons.2 i b).mpr (.inr ⟨p,pb,step⟩),jd,h⟩
  · rintro ⟨_,i,iw,l,lw,il,a,j,b,ia,jb,jbl⟩
    refine ⟨i,iw,l,lw,(table i l k).mpr ⟨iw,lw,il⟩,?_⟩
    rcases (cons.2 i a).mp ia with ⟨e,ea⟩ | ⟨p,pa,step⟩
    · subst a
      obtain ⟨jw,bw⟩ := fy.bound_l jb
      obtain ⟨c,cw,d,dw,cb,jd⟩ := (at_y j b).mpr jb
      exact .inl ⟨e,j,jw,b,bw,c,cw,d,dw,(table j b l).mpr ⟨jw,bw,jbl⟩,cb,jd⟩
    · have pw := ow₀.transitive i iw p step.predecessor_mem
      obtain ⟨m,pm⟩ := oc_pair_exists_l I Z (ow₀.mem pw) (ow₀.mem lw)
      have mw := oc_pair_natural_l I Z hw pw lw pm
      obtain ⟨c,sc,mc⟩ := (tail.2 m).mpr ⟨mw,p,pw,l,lw,pm,a,j,b,pa,jb,jbl⟩
      obtain ⟨b,bw,d,dw,cb,md⟩ := (at_x m c).mpr mc
      exact .inr ⟨p,pw,m,mw,c,(tail.1.1.bound_l mc).2,b,bw,d,dw,
        step,(table p l m).mpr ⟨pw,lw,pm⟩,sc,cb,md⟩

/-- 任何拥有同一图的模型都可求值，输入实数和参数列可以在该模型中新出现。 -/
theorem kq_join_eval_l {ω L J N o F g x y r s t z : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ a, ¬ M.mem a o)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (space : Fseq_space_d I ω ω F) (gmap : Pf_map_d I ω F g)
    (read : ∀ u v n, Rd_entry_d u v g → M.mem n ω → Fn0_d n ω u → Kq_join_prefix_d ω L J N o n u v)
    (fr : Fn0_d ω ω r) (fy : Fn0_d ω ω y) (rp : Rp_d I N x y r)
    (cons : Cons_d I o y s t) (tail : Rs_pack_d I ω s x) (joined : Rs_pack_d I ω t z) :
    Pf_eval_d g r z := by
  intro u v uv ur p pv
  obtain ⟨n,nw,fu⟩ := (space u).mp (gmap.function.input_mem_of_pairMember uv)
  have law := read u v n uv nw (fn0_of_function_l K fu)
  obtain ⟨k,kn,d,dw,tag⟩ := law.2.1.1 p pv
  have kw := (hw.isOrdinal K).transitive n nw k kn
  have bit := (kq_join_bit_restrict_l Z (N := N) (o := o) hw table nw kn law.1 (fn0_function_l K fr).1 ur).trans
    (kq_join_bit_cons_l Z hw prod digits table fy rp cons tail joined kw)
  have hit : Rd_entry_d k d z := by
    rcases (law.2.2 k kn d dw).mp ⟨p,tag,pv⟩ with ⟨step,h⟩ | ⟨ed,no⟩
    · obtain ⟨e,se,ke⟩ := bit.mp h
      exact se.eq Z.1 step ▸ ke
    · subst d
      obtain ⟨e,_,ke⟩ := joined.1.1.2.1 k kw
      rcases joined.1.2 k e ke with he | se
      · exact (Z.1.eq_of_same_members e o (fun a => iff_of_false (he a) (zero a))) ▸ ke
      · exact (no (bit.mpr ⟨e,se,ke⟩)).elim
  obtain ⟨p',tag',pz⟩ := hit
  exact kpair_unique_l M Z.1 tag' tag ▸ pz

end YesMetaZFC.SetTheory.Pmax
