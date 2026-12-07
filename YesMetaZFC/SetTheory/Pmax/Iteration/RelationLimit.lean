import YesMetaZFC.SetTheory.Pmax.Iteration.RelationPair
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 原关系双行的直接极限与精确成员截面 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 每一行的比较图满到大行中指定对象的成员，并与两行的过渡箭头交换。 -/
structure Il_pair_rows_d (I : kpair_convention_l.Interpretation M) (B Q G Q' G' A F : M.Domain) : Prop where
  marker : M.IsSetFunction I A
  marker_domain : M.IsDomainOf I B A
  factor : M.IsSetFunction I F
  factor_domain : M.IsDomainOf I B F
  row : ∀ i m f c X R d Y S, Rd_entry_d i m A → Rd_entry_d i f F →
    Rd_entry_d i c Q → Rd_entry_d i d Q' → Smdl_d I c X R → Smdl_d I d Y S →
    M.mem m Y ∧ M.IsSetInjectionFromTo I f X Y ∧
    (∀ y, Rd_entry_d y m S ↔ ∃ x, Rd_entry_d x y f) ∧
    ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (Rd_entry_d x y R ↔ Rd_entry_d a b S)
  marker_move : ∀ i j g m n, It_map_d G' i j g → Rd_entry_d i m A → Rd_entry_d j n A → Rd_entry_d m n g
  commute : ∀ i j g h f f', It_map_d G i j g → It_map_d G' i j h → Rd_entry_d i f F → Rd_entry_d j f' F →
    ∀ x y a b, Rd_entry_d x y g → Rd_entry_d x a f → Rd_entry_d a b h → Rd_entry_d y b f'

set_predicate Il_limit_row_d / il_limit_row_m (P P' F i x y) in M :=
  ⟪∃ u v f a b, rd_entry_sat_l(i,u,P) ∧ rd_entry_sat_l(i,v,P') ∧ rd_entry_sat_l(i,f,F) ∧
    rd_entry_sat_l(a,x,u) ∧ rd_entry_sat_l(a,b,f) ∧ rd_entry_sat_l(b,y,v)⟫

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从实际历史的一行恢复大模型中的小截面及全内部同构。 -/
theorem Il_pair_rows_d.cut_l {ω B Q G Q' G' A F i m f c X R d Y S : M.Domain}
    (h : Il_pair_rows_d I B Q G Q' G' A F) (hw : M.IsOmega ω)
    (im : Rd_entry_d i m A) (if₀ : Rd_entry_d i f F) (ic : Rd_entry_d i c Q) (id : Rd_entry_d i d Q')
    (mx : Smdl_d I c X R) (my : Smdl_d I d Y S) :
    ∃ D e V, M.mem m Y ∧ (∀ y, M.mem y D ↔ Rd_entry_d y m S) ∧ Ssub_d I d e Y S D V ∧
      M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f := by
  obtain_dep ⟨hm,ff,onto,rel⟩ := h.row i m f c X R d Y S im if₀ ic id mx my
  obtain_dep ⟨x,hx⟩ := mx.2.1
  obtain_dep ⟨y,_,xy⟩ := ff.1.2.2 x hx
  obtain_dep ⟨D,e,V,sub,cut⟩ := il_cut_exists_l Z my ⟨y,(onto y).mpr ⟨x,xy⟩⟩
  have fd : M.IsSetFunctionFromTo I f X D := ⟨ff.1.1,ff.1.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := ff.1.2.2 x hx
    exact ⟨y,(cut y).mpr ((onto y).mpr ⟨x,xy⟩),xy⟩⟩
  have fd' : M.IsSetBijectionFromTo I f X D := ⟨⟨fd,ff.2⟩,fun y hy => by
    obtain_dep ⟨x,xy⟩ := (onto y).mp ((cut y).mp hy)
    exact ⟨x,fd.input_mem_of_pairMember xy,xy⟩⟩
  have iso := smap_of_iso_l I Z hw mx sub.target fd' (fun x y a b xa yb =>
    (rel x y a b xa yb).trans ((sub.relation a b).trans
      ((and_iff_right (fd.output_mem_of_pairMember xa)).trans (and_iff_right (fd.output_mem_of_pairMember yb)))).symm)
  exact_pack ⟨D,e,V,hm,cut,sub,fd',iso⟩

/-- 同步坍塌给出的原始大小模型产生长度一的实际双行史。比较图是小截面的恒等图。 -/
theorem il_pair_root_l {ω d D V c N R m : M.Domain} (hw : M.IsOmega ω)
    (sub : Ssub_d I c d N R D V) (hm : M.mem m N) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) :
    ∃ z α T Q G Q' G' A F f, (∀ x, ¬ M.mem x z) ∧ M.SuccessorOf α z ∧
      It_diagram_d I ω α T Q G ∧ It_diagram_d I ω α T Q' G' ∧ Il_pair_rows_d I α Q G Q' G' A F ∧
      (∀ i j, Rd_entry_d i j T ↔ M.mem i α ∧ M.mem j α ∧ (i = j ∨ M.mem i j)) ∧
      Rd_entry_d z d Q ∧ Rd_entry_d z c Q' ∧ Rd_entry_d z m A ∧ Rd_entry_d z f F ∧
      ∀ x y, Rd_entry_d x y f ↔ M.mem x D ∧ x = y := by
  obtain_dep ⟨z,hz,zω⟩ := hw.1.1
  obtain_dep ⟨α,hα,αω⟩ := hw.1.2 z zω
  obtain_dep ⟨T,order,lin,_⟩ := it_linear_order_l (ZF.modelsKP Z) (hw.members_areOrdinals (ZF.modelsKP Z) α αω)
  obtain_dep ⟨Q,G,f,small,qs,gs,fs⟩ := it_constant_diagram_l Z hw order sub.target
  obtain_dep ⟨Q',G',g,large,qt,gt,gr⟩ := it_constant_diagram_l Z hw order sub.source
  obtain_dep ⟨C,hC⟩ := KP.exists_singleton (ZF.modelsKP Z) m
  obtain_dep ⟨E,hE⟩ := KP.exists_singleton (ZF.modelsKP Z) f
  obtain_dep ⟨A,fa,as⟩ := ZF.exists_constantFunction Z I (source := α) ((hC m).mpr rfl)
  obtain_dep ⟨F,ff,fr⟩ := ZF.exists_constantFunction Z I (source := α) ((hE f).mpr rfl)
  have qz := (qs z d).mpr ⟨hα.predecessor_mem,rfl⟩
  have tz := (qt z c).mpr ⟨hα.predecessor_mem,rfl⟩
  have root := (gs z z f).mpr ⟨order.refl z hα.predecessor_mem,rfl⟩
  have fn := (small.elementary z z f d D V d D V root qz qz sub.target sub.target).1
  refine_pack ⟨z,α,T,Q,G,Q',G',A,F,f,hz,hα,small,large,⟨fa.1,fa.2.1,ff.1,ff.2.1,?_,?_,?_⟩,lin,qz,tz,
    (as z m).mpr ⟨hα.predecessor_mem,rfl⟩,(fr z f).mpr ⟨hα.predecessor_mem,rfl⟩,fs⟩
  · intro i a u d₀ D₀ V₀ c₀ N₀ R₀ ia iu id ic sm lg
    have ea := ((as i a).mp ia).2
    have eu := ((fr i u).mp iu).2
    have ed := ((qs i d₀).mp id).2
    have ec := ((qt i c₀).mp ic).2
    subst a u d₀ c₀
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I sm sub.target
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I lg sub.source
    refine ⟨hm,⟨fn.1.mono_target_l I sub.subset,fn.2⟩,?_,?_⟩
    · intro y
      exact (cut y).symm.trans ⟨fun hy => ⟨y,(fs y y).mpr ⟨hy,rfl⟩⟩,
        fun ⟨x,xy⟩ => ((fs x y).mp xy).2 ▸ ((fs x y).mp xy).1⟩
    · intro x y a b xa yb
      obtain ⟨hx,rfl⟩ := (fs x a).mp xa
      obtain ⟨hy,rfl⟩ := (fs y b).mp yb
      exact (sub.relation x y).trans ((and_iff_right hx).trans (and_iff_right hy))
  · intro i j k a b ik ia jb
    have ea := ((as i a).mp ia).2
    have eb := ((as j b).mp jb).2
    have ek := ((gt i j k).mp ik).2
    subst a b k
    exact (gr m m).mpr ⟨hm,rfl⟩
  · intro i j a b u v ia ib iu jv x y p q xy xp pq
    have ea := ((gs i j a).mp ia).2
    have eb := ((gt i j b).mp ib).2
    have eu := ((fr i u).mp iu).2
    have ev := ((fr j v).mp jv).2
    subst a b u v
    exact (fs y q).mpr ⟨((fs x y).mp xy).2 ▸ ((fs x p).mp xp).1,
      ((fs x y).mp xy).2.symm.trans (((fs x p).mp xp).2.trans ((gr p q).mp pq).2)⟩

/-- 两份有覆盖的初等锥确定同一双行极限比较。像精确为大极限中标记对象的成员。 -/
theorem il_pair_cones_l {ω α T B Q G Q' G' A F c X R P d Y S P' : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (br : It_branch_d α T B) (h : Il_pair_rows_d I B Q G Q' G' A F)
    (cp : It_cone_d I ω B Q G c X R P) (cq : It_cone_d I ω B Q' G' d Y S P') :
    ∃ m D e V f, M.mem m Y ∧
      (∀ i a g, Rd_entry_d i a A → Rd_entry_d i g P' → Rd_entry_d a m g) ∧
      (∀ y, M.mem y D ↔ Rd_entry_d y m S) ∧ Ssub_d I d e Y S D V ∧
      M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y) := by
  have c₁ := cp.model
  have c₂ := cq.model
  obtain_dep ⟨L,order,ls⟩ := br.order_l (ZF.modelsKP Z) small.order
  have go i j (hi : M.mem i B) (hj : M.mem j B) : ∃ k, M.mem k B ∧ Rd_entry_d i k T ∧ Rd_entry_d j k T := by
    obtain_dep ⟨k,hk,a,b⟩ := order.directed i j hi hj
    exact ⟨k,hk,((ls i k).mp a).2.2,((ls j k).mp b).2.2⟩
  have advance {i j x y} (ij : Rd_entry_d i j T) (hj : M.mem j B)
      (a : Il_limit_row_d P P' F i x y) : Il_limit_row_d P P' F j x y := by
    obtain_dep ⟨u,v,f,a,b,iu,iv,if₀,ax,ab,by₀⟩ := a
    obtain_dep ⟨g,ig⟩ := small.map_l Z ij
    obtain_dep ⟨k,ik⟩ := large.map_l Z ij
    obtain_dep ⟨c₀,X₀,R₀,ci,mi⟩ := small.model_l Z ((small.order.bound i j ij).1)
    obtain_dep ⟨c₁,X₁,R₁,cj,mj⟩ := small.model_l Z (br.subset j hj)
    obtain_dep ⟨d₀,Y₀,S₀,di,ni⟩ := large.model_l Z ((large.order.bound i j ij).1)
    obtain_dep ⟨d₁,Y₁,S₁,dj,nj⟩ := large.model_l Z (br.subset j hj)
    have fg := small.elementary i j g c₀ X₀ R₀ c₁ X₁ R₁ ig ci cj mi mj
    have fk := large.elementary i j k d₀ Y₀ S₀ d₁ Y₁ S₁ ik di dj ni nj
    have fu := cp.elementary i u c₀ X₀ R₀ iu ci mi
    have fv := cq.elementary i v d₀ Y₀ S₀ iv di ni
    obtain_dep ⟨a',_,aa⟩ := fg.1.1.2.2 a (fu.1.1.input_mem_of_pairMember ax)
    obtain_dep ⟨b',_,bb⟩ := fk.1.1.2.2 b (fv.1.1.input_mem_of_pairMember by₀)
    obtain_dep ⟨u',ju⟩ := (cp.domain j).mp hj
    obtain_dep ⟨v',jv⟩ := (cq.domain j).mp hj
    obtain_dep ⟨f',jf⟩ := (h.factor_domain j).mp hj
    obtain_dep ⟨s,as,ax'⟩ := ((cp.toIt_embedding_d.comp_l Z small br.subset ig iu ju).2 a x).mp ax
    obtain_dep ⟨t,bt,by'⟩ := ((cq.toIt_embedding_d.comp_l Z large br.subset ik iv jv).2 b y).mp by₀
    exact_pack ⟨u',v',f',a',b',ju,jv,jf,fg.1.1.1.2 a s a' as aa ▸ ax',
      h.commute i j g k f f' ig ik if₀ jf a a' b b' aa ab bb,fk.1.1.1.2 b t b' bt bb ▸ by'⟩
  have same {i x y z w} (a : Il_limit_row_d P P' F i x y) (t : Il_limit_row_d P P' F i z w) :
      (x = z ↔ y = w) ∧ (Rd_entry_d x z R ↔ Rd_entry_d y w S) := by
    obtain_dep ⟨u,v,f,a,b,iu,iv,if₀,ax,ab,by₀⟩ := a
    obtain_dep ⟨u',v',f',r,s,iu',iv',if',rz,rs,sw⟩ := t
    have eu := cp.function.2 i u u' iu iu'
    have ev := cq.function.2 i v v' iv iv'
    have ef := h.factor.2 i f f' if₀ if'
    subst u' v' f'
    have hi := br.subset i ((cp.domain i).mpr ⟨u,iu⟩)
    obtain_dep ⟨c₀,X₀,R₀,ic,mc⟩ := small.model_l Z hi
    obtain_dep ⟨d₀,Y₀,S₀,id,md⟩ := large.model_l Z hi
    obtain_dep ⟨m,im⟩ := (h.marker_domain i).mp ((cp.domain i).mpr ⟨u,iu⟩)
    obtain_dep ⟨_,ff,_,rel⟩ := h.row i m f c₀ X₀ R₀ d₀ Y₀ S₀ im if₀ ic id mc md
    have hu := cp.elementary i u c₀ X₀ R₀ iu ic mc
    have hv := cq.elementary i v d₀ Y₀ S₀ iv id md
    refine ⟨⟨fun e => ?_,fun e => ?_⟩,((hu.relation_l I Z hw mc c₁ ax rz).symm.trans
      ((rel a r b s ab rs).trans (hv.relation_l I Z hw md c₂ by₀ sw)))⟩
    · have ar := hu.1.2 a r z (e ▸ ax) rz
      have bs := ff.1.1.2 r b s (ar ▸ ab) rs
      exact hv.1.1.1.2 s y w (bs ▸ by₀) sw
    · have bs := hv.1.2 b s w (e ▸ by₀) sw
      have ar := ff.2 a r s (bs ▸ ab) rs
      exact hu.1.1.1.2 r x z (ar ▸ ax) rz
  have compare {i j x y z w} (a : Il_limit_row_d P P' F i x y) (b : Il_limit_row_d P P' F j z w) :
      (x = z ↔ y = w) ∧ (Rd_entry_d x z R ↔ Rd_entry_d y w S) := by
    have side {i x y} : Il_limit_row_d P P' F i x y → M.mem i B :=
      fun ⟨u,_,_,_,_,iu,_⟩ => (cp.domain i).mpr ⟨u,iu⟩
    obtain_dep ⟨k,hk,ik,jk⟩ := go i j (side a) (side b)
    exact same (advance ik hk a) (advance jk hk b)
  have paired x (hx : M.mem x X) : ∃ y i, Il_limit_row_d P P' F i x y := by
    obtain_dep ⟨i,u,a,iu,ax⟩ := cp.cover x hx
    have hi := (cp.domain i).mpr ⟨u,iu⟩
    obtain_dep ⟨v,iv⟩ := (cq.domain i).mp hi
    obtain ⟨f,if₀⟩ := (h.factor_domain i).mp hi
    obtain_dep ⟨m,im⟩ := (h.marker_domain i).mp hi
    obtain_dep ⟨c₀,X₀,R₀,ic,mc⟩ := small.model_l Z (br.subset i hi)
    obtain_dep ⟨d₀,Y₀,S₀,id,md⟩ := large.model_l Z (br.subset i hi)
    have fu := cp.elementary i u c₀ X₀ R₀ iu ic mc
    have fv := cq.elementary i v d₀ Y₀ S₀ iv id md
    have ff := (h.row i m f c₀ X₀ R₀ d₀ Y₀ S₀ im if₀ ic id mc md).2.1
    obtain_dep ⟨b,hb,ab⟩ := ff.1.2.2 a (fu.1.1.input_mem_of_pairMember ax)
    obtain_dep ⟨y,_,by₀⟩ := fv.1.1.2.2 b hb
    exact_pack ⟨y,i,u,v,f,a,b,iu,iv,if₀,ax,ab,by₀⟩
  have read {i x y} (h : Il_limit_row_d P P' F i x y) : M.mem x X ∧ M.mem y Y := by
    obtain_dep ⟨u,v,f,a,b,iu,iv,if₀,ax,ab,by₀⟩ := h
    have hi := br.subset i ((cp.domain i).mpr ⟨u,iu⟩)
    obtain_dep ⟨c₀,X₀,R₀,ic,mc⟩ := small.model_l Z hi
    obtain_dep ⟨d₀,Y₀,S₀,id,md⟩ := large.model_l Z hi
    exact ⟨(cp.elementary i u c₀ X₀ R₀ iu ic mc).1.1.output_mem_of_pairMember ax,
      (cq.elementary i v d₀ Y₀ S₀ iv id md).1.1.output_mem_of_pairMember by₀⟩
  have mark_image i a v (ia : Rd_entry_d i a A) (iv : Rd_entry_d i v P') : ∃ y, M.mem y Y ∧ Rd_entry_d a y v := by
    have hi := (h.marker_domain i).mpr ⟨a,ia⟩
    obtain ⟨f,if₀⟩ := (h.factor_domain i).mp hi
    obtain_dep ⟨c₀,X₀,R₀,ic,mc⟩ := small.model_l Z (br.subset i hi)
    obtain_dep ⟨d₀,Y₀,S₀,id,md⟩ := large.model_l Z (br.subset i hi)
    exact (cq.elementary i v d₀ Y₀ S₀ iv id md).1.1.2.2 a (h.row i a f c₀ X₀ R₀ d₀ Y₀ S₀ ia if₀ ic id mc md).1
  obtain_dep ⟨x,hx⟩ := c₁.2.1
  obtain_dep ⟨i,u,_,iu,_⟩ := cp.cover x hx
  have hi := (cp.domain i).mpr ⟨u,iu⟩
  obtain_dep ⟨a,ia⟩ := (h.marker_domain i).mp hi
  obtain_dep ⟨v,iv⟩ := (cq.domain i).mp hi
  obtain_dep ⟨m,hm,am⟩ := mark_image i a v ia iv
  have marks j b w (jb : Rd_entry_d j b A) (jw : Rd_entry_d j w P') : Rd_entry_d b m w := by
    obtain_dep ⟨k,hk,ik,jk⟩ := go i j hi ((h.marker_domain j).mpr ⟨b,jb⟩)
    obtain_dep ⟨n,kn⟩ := (h.marker_domain k).mp hk
    obtain_dep ⟨g,ig⟩ := large.map_l Z ik
    obtain_dep ⟨l,jl⟩ := large.map_l Z jk
    obtain_dep ⟨r,kr⟩ := (cq.domain k).mp hk
    have an := h.marker_move i k g a n ig ia kn
    have bn := h.marker_move j k l b n jl jb kn
    obtain_dep ⟨n',an',n'm⟩ := ((cq.toIt_embedding_d.comp_l Z large br.subset ig iv kr).2 a m).mp am
    obtain_dep ⟨d₀,Y₀,S₀,id,md⟩ := large.model_l Z (br.subset i hi)
    obtain_dep ⟨d₁,Y₁,S₁,kd,nd⟩ := large.model_l Z (br.subset k hk)
    have fg := large.elementary i k g d₀ Y₀ S₀ d₁ Y₁ S₁ ig id kd md nd
    have en := fg.1.1.1.2 a n' n an' an
    exact cq.commute j k l w r jl jw kr b n m bn (en ▸ n'm)
  have cover y : Rd_entry_d y m S ↔ ∃ x i, Il_limit_row_d P P' F i x y := by
    constructor
    · intro ym
      -- 大极限元素与内部小模型的标记可在代表所属的同一阶段比较。
      obtain_dep ⟨j,w,b,jw,by₀⟩ := cq.cover y (c₂.2.2.2 y m ym).1
      have hj := (cq.domain j).mpr ⟨w,jw⟩
      obtain_dep ⟨n,jn⟩ := (h.marker_domain j).mp hj
      obtain_dep ⟨f,jf⟩ := (h.factor_domain j).mp hj
      obtain_dep ⟨u,ju⟩ := (cp.domain j).mp hj
      obtain_dep ⟨c₀,X₀,R₀,jc,mc⟩ := small.model_l Z (br.subset j hj)
      obtain_dep ⟨d₀,Y₀,S₀,jd,md⟩ := large.model_l Z (br.subset j hj)
      have fw := cq.elementary j w d₀ Y₀ S₀ jw jd md
      have fu := cp.elementary j u c₀ X₀ R₀ ju jc mc
      obtain_dep ⟨_,ff,onto,_⟩ := h.row j n f c₀ X₀ R₀ d₀ Y₀ S₀ jn jf jc jd mc md
      have bn := (fw.relation_l I Z hw md c₂ by₀ (marks j n w jn jw)).mpr ym
      obtain_dep ⟨a,ab⟩ := (onto b).mp bn
      obtain_dep ⟨x,_,ax⟩ := fu.1.1.2.2 a (ff.1.input_mem_of_pairMember ab)
      exact_pack ⟨x,j,u,w,f,a,b,ju,jw,jf,ax,ab,by₀⟩
    · rintro ⟨x,j,u,w,f,a,b,ju,jw,jf,ax,ab,by₀⟩
      have hj := (cq.domain j).mpr ⟨w,jw⟩
      obtain_dep ⟨n,jn⟩ := (h.marker_domain j).mp hj
      obtain_dep ⟨c₀,X₀,R₀,jc,mc⟩ := small.model_l Z (br.subset j hj)
      obtain_dep ⟨d₀,Y₀,S₀,jd,md⟩ := large.model_l Z (br.subset j hj)
      have fw := cq.elementary j w d₀ Y₀ S₀ jw jd md
      have onto := (h.row j n f c₀ X₀ R₀ d₀ Y₀ S₀ jn jf jc jd mc md).2.2.1
      exact (fw.relation_l I Z hw md c₂ by₀ (marks j n w jn jw)).mp ((onto b).mpr ⟨a,ab⟩)
  obtain_dep ⟨y,i₀,hy⟩ := paired x hx
  obtain_dep ⟨D,e,V,sub,cut⟩ := il_cut_exists_l Z c₂ ⟨y,(cover y).mpr ⟨x,i₀,hy⟩⟩
  let ρ : Env M 3 := ⟨fun i => [P,P',F].get i,fun _ => P⟩
  let φ : BinarySchema 3 := {code := closedₛ .existsE (il_limit_row_m (.bound 3) (.bound 4) (.bound 5) .newest (.bound 2) (.bound 1))}
  have spec x y : φ.denote ρ x y ↔ ∃ i, Il_limit_row_d P P' F i x y := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,il_limit_row_sat_l Z.1]; rfl
  obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := D)
    (fun x hx => by obtain_dep ⟨y,i,h⟩ := paired x hx; exact ⟨y,(spec x y).mpr ⟨i,h⟩⟩)
    (fun x _ y z a b => by
      obtain_dep ⟨i,ha⟩ := (spec x y).mp a
      obtain_dep ⟨j,hb⟩ := (spec x z).mp b
      exact (compare ha hb).1.mp rfl)
    (fun x y _ h => (cut y).mpr ((cover y).mpr ⟨x,(spec x y).mp h⟩))
  have vals x y : Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y :=
    (graph x y).trans ((and_congr_right fun _ => spec x y).trans ⟨And.right,fun ⟨i,h⟩ => ⟨(read h).1,i,h⟩⟩)
  have bij : M.IsSetBijectionFromTo I f X D := ⟨⟨ff,fun x z y a b => by
    obtain_dep ⟨i,ha⟩ := (vals x y).mp a
    obtain_dep ⟨j,hb⟩ := (vals z y).mp b
    exact (compare ha hb).1.mpr rfl⟩,fun y hy => by
    obtain_dep ⟨x,i,h⟩ := (cover y).mp ((cut y).mp hy)
    exact ⟨x,(read h).1,(vals x y).mpr ⟨i,h⟩⟩⟩
  have iso := smap_of_iso_l I Z hw c₁ sub.target bij (fun x z y w a b => by
    obtain_dep ⟨i,ha⟩ := (vals x y).mp a
    obtain_dep ⟨j,hb⟩ := (vals z w).mp b
    exact (compare ha hb).2.trans ((sub.relation y w).trans
      ((and_iff_right (ff.output_mem_of_pairMember a)).trans (and_iff_right (ff.output_mem_of_pairMember b)))).symm)
  exact_pack ⟨m,D,e,V,f,hm,marks,cut,sub,bij,iso,vals⟩

private theorem il_branch_cone_l {ω α T B Q G : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω α T Q G)
    (br : It_branch_d α T B) (ne : ∃ i, M.mem i B) : ∃ c X R P, It_cone_d I ω B Q G c X R P := by
  obtain_dep ⟨L,A,p,H,V,q,c,X,R,_,s,u,l,model⟩ := it_branch_data_l Z hw diagram br ne
  obtain_dep ⟨f,fe,fv⟩ := smap_identity_l I Z (c := c) (X := X) hw
  obtain_dep ⟨P,_,cone,_,_,_⟩ := it_limit_cone_l Z hw diagram br.subset s u l model model fe
    (fun x hx => ⟨x,hx,(fv x x).mpr ⟨hx,rfl⟩⟩)
  exact ⟨c,X,R,P,cone⟩

/-- 给定小迭代史原来的极限及全部初等腿，构造大极限和精确比较图。 -/
theorem il_given_limit_l {ω α T B Q G Q' G' A F c X R P : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (br : It_branch_d α T B) (h : Il_pair_rows_d I B Q G Q' G' A F)
    (cp : It_cone_d I ω B Q G c X R P) :
    ∃ d Y S P' m D e V f, It_cone_d I ω B Q' G' d Y S P' ∧ M.mem m Y ∧
      (∀ i a g, Rd_entry_d i a A → Rd_entry_d i g P' → Rd_entry_d a m g) ∧
      (∀ y, M.mem y D ↔ Rd_entry_d y m S) ∧ Ssub_d I d e Y S D V ∧
      M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y) := by
  obtain_dep ⟨x,hx⟩ := cp.model.2.1
  obtain_dep ⟨i,u,_,iu,_⟩ := cp.cover x hx
  obtain_dep ⟨d,Y,S,P',cq⟩ := il_branch_cone_l Z hw large br ⟨i,(cp.domain i).mpr ⟨u,iu⟩⟩
  obtain_dep ⟨m,D,e,V,f,rest⟩ := il_pair_cones_l Z hw small large br h cp cq
  exact_pack ⟨d,Y,S,P',m,D,e,V,f,cq,rest⟩

/-- 同时构造不指定表示的两份实际原关系极限。 -/
theorem il_pair_limit_l {ω α T B Q G Q' G' A F : M.Domain}
    (hw : M.IsOmega ω) (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (br : It_branch_d α T B) (ne : ∃ i, M.mem i B) (h : Il_pair_rows_d I B Q G Q' G' A F) :
    ∃ c X R P d Y S P' m D e V f,
      It_cone_d I ω B Q G c X R P ∧ It_cone_d I ω B Q' G' d Y S P' ∧ M.mem m Y ∧
      (∀ i a g, Rd_entry_d i a A → Rd_entry_d i g P' → Rd_entry_d a m g) ∧
      (∀ y, M.mem y D ↔ Rd_entry_d y m S) ∧ Ssub_d I d e Y S D V ∧
      M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y) := by
  obtain_dep ⟨c,X,R,P,cp⟩ := il_branch_cone_l Z hw small br ne
  obtain_dep ⟨d,Y,S,P',m,D,e,V,f,rest⟩ := il_given_limit_l Z hw small large br h cp
  exact_pack ⟨c,X,R,P,d,Y,S,P',m,D,e,V,f,cp,rest⟩

end YesMetaZFC.SetTheory.Pmax
