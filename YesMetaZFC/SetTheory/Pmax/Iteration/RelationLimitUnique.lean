import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput

/-! # 共同前缀的传递极限与所有极限腿唯一 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 任取一个足够晚的共同旧行，两边的极限腿就会对同一实际代表给同样的隶属读值。
    两边的满覆盖与传递性因此识别实际目标及每条末腿。 -/
theorem il_limit_transitive_unique_l
    {ω α α' T T' Q Q' G G' β c X R d Y S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (a : It_diagram_d I ω α T Q G) (b : It_diagram_d I ω α' T' Q' G')
    (lin : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (lin' : ∀ i j, M.mem j α' → M.mem i j → Rd_entry_d i j T')
    (lim : Il_input_limits_d Z α Q G) (lim' : Il_input_limits_d Z α' Q' G')
    (trRows : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d I c X R)
    (l : M.IsLimitOrdinal β) (h : M.mem β α) (h' : M.mem β α')
    (mc : Rd_entry_d β c Q) (md : Rd_entry_d β d Q')
    (m : Smem_d I c X R) (m' : Smem_d I d Y S) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (old : ∀ i, M.mem i β → ∀ c, Rd_entry_d i c Q → Rd_entry_d i c Q')
    (oldMap : ∀ i j, M.mem j β → (i = j ∨ M.mem i j) → ∀ f, It_map_d G i j f → It_map_d G' i j f) :
    X = Y ∧ c = d ∧ R = S ∧
      ∀ i, M.mem i β → ∀ f g, It_map_d G i β f → It_map_d G' i β g → f = g := by
  have row i (hi : M.mem i β) : ∃ c X R, Rd_entry_d i c Q ∧ Rd_entry_d i c Q' ∧ Smem_d I c X R := by
    obtain_dep ⟨c,ic⟩ := (a.model_domain i).mp (a.order.ordinal.transitive β h i hi)
    obtain_dep ⟨X,R,m⟩ := trRows i c ic
    exact_pack ⟨c,X,R,ic,old i hi c ic,m⟩
  have legs i (hi : M.mem i β) : ∃ f g, It_map_d G i β f ∧ It_map_d G' i β g := by
    obtain_dep ⟨f,fi⟩ := a.map_l Z (lin i β h hi)
    obtain_dep ⟨g,gi⟩ := b.map_l Z (lin' i β h' hi)
    exact ⟨f,g,fi,gi⟩
  let Pair (x y : M.Domain) := ∃ i f g s, M.mem i β ∧ It_map_d G i β f ∧ It_map_d G' i β g ∧
    Rd_entry_d s x f ∧ Rd_entry_d s y g
  have lr x (hx : M.mem x X) : ∃ y, M.mem y Y ∧ Pair x y := by
    obtain_dep ⟨i,hi,f,s,fi,sx⟩ := lim β c X R h l mc m.1 x hx
    obtain_dep ⟨_,g,_,gi⟩ := legs i hi
    obtain_dep ⟨e,A,T,ie,ie',tm⟩ := row i hi
    have f' := a.elementary i β f e A T c X R fi ie mc tm.1 m.1
    have g' := b.elementary i β g e A T d Y S gi ie' md tm.1 m'.1
    obtain_dep ⟨y,hy,sy⟩ := g'.1.1.2.2 s (f'.1.1.input_mem_of_pairMember sx)
    exact_pack ⟨y,hy,i,f,g,s,hi,fi,gi,sx,sy⟩
  have rl y (hy : M.mem y Y) : ∃ x, M.mem x X ∧ Pair x y := by
    obtain_dep ⟨i,hi,g,s,gi,sy⟩ := lim' β d Y S h' l md m'.1 y hy
    obtain_dep ⟨f,_,fi,_⟩ := legs i hi
    obtain_dep ⟨e,A,T,ie,ie',tm⟩ := row i hi
    have f' := a.elementary i β f e A T c X R fi ie mc tm.1 m.1
    have g' := b.elementary i β g e A T d Y S gi ie' md tm.1 m'.1
    obtain_dep ⟨x,hx,sx⟩ := f'.1.1.2.2 s (g'.1.1.input_mem_of_pairMember sy)
    exact_pack ⟨x,hx,i,f,g,s,hi,fi,gi,sx,sy⟩
  have edge {x y u v} (p : Pair x y) (q : Pair u v) : M.mem x u ↔ M.mem y v := by
    obtain_dep ⟨i,f,g,s,hi,fi,gi,sx,sy⟩ := p
    obtain_dep ⟨j,f',g',t,hj,fj,gj,tu,tv⟩ := q
    obtain_dep ⟨n,hn,in',jn⟩ : ∃ n, M.mem n β ∧ (i = n ∨ M.mem i n) ∧ (j = n ∨ M.mem j n) := by
      rcases l.1.wellOrder.linear.compare i hi j hj with eq | ij | ji
      · exact ⟨j,hj,.inl (Z.1.eq_of_same_members i j eq),.inl rfl⟩
      · exact ⟨j,hj,.inr ij,.inl rfl⟩
      · exact ⟨i,hi,.inl rfl,.inr ji⟩
    obtain_dep ⟨F,H,fn,hn'⟩ := legs n hn
    obtain_dep ⟨e,A,N,en,en',tm⟩ := row n hn
    have fm := a.elementary n β F e A N c X R fn en mc tm.1 m.1
    have hm := b.elementary n β H e A N d Y S hn' en' md tm.1 m'.1
    have lift {i f g s x y} (hi : M.mem i β) (in' : i = n ∨ M.mem i n)
        (fi : It_map_d G i β f) (gi : It_map_d G' i β g) (sx : Rd_entry_d s x f) (sy : Rd_entry_d s y g) :
        ∃ z, Rd_entry_d z x F ∧ Rd_entry_d z y H := by
      obtain_dep ⟨b',B,U,bi,bi',bm⟩ := row i hi
      have ff := a.elementary i β f b' B U c X R fi bi mc bm.1 m.1
      have ha := a.order.ordinal.transitive β h n hn
      have ord : Rd_entry_d i n T :=
        in'.elim (fun e => e.symm ▸ a.order.refl n ha) (fun h => lin i n ha h)
      obtain_dep ⟨r,ir⟩ := a.map_l Z ord
      have ir' := oldMap i n hn in' r ir
      have rm := a.elementary i n r b' B U e A N ir bi en bm.1 tm.1
      obtain_dep ⟨z,ha,sz⟩ := rm.1.1.2.2 s (ff.1.1.input_mem_of_pairMember sx)
      obtain_dep ⟨x',_,zx⟩ := fm.1.1.2.2 z ha
      obtain_dep ⟨y',_,zy⟩ := hm.1.1.2.2 z ha
      have e := ff.1.1.1.2 s x' x (a.comp i n β r F f ir fn fi s z x' sz zx) sx
      have gg := b.elementary i β g b' B U d Y S gi bi' md bm.1 m'.1
      have d := gg.1.1.1.2 s y' y (b.comp i n β r H g ir' hn' gi s z y' sz zy) sy
      exact ⟨z,e ▸ zx,d ▸ zy⟩
    obtain_dep ⟨z,zx,zy⟩ := lift hi in' fi gi sx sy
    obtain_dep ⟨w,wu,wv⟩ := lift hj jn fj gj tu tv
    exact (Smap_d.member_l I Z hw tm m fm zx wu).symm.trans (Smap_d.member_l I Z hw tm m' hm zy wv)
  have same x : ∀ y, Pair x y → x = y := by
    induction x using wf.induction with
    | h x ih =>
      intro y p
      have p' := p
      obtain_dep ⟨i,f,g,s,hi,fi,gi,sx,sy⟩ := p'
      obtain_dep ⟨e,A,T,eQ,eQ',t⟩ := row i hi
      have hx := (a.elementary i β f e A T c X R fi eQ mc t.1 m.1).1.1.output_mem_of_pairMember sx
      have hy := (b.elementary i β g e A T d Y S gi eQ' md t.1 m'.1).1.1.output_mem_of_pairMember sy
      apply Z.1.eq_of_same_members
      intro v
      constructor
      · intro vx
        obtain_dep ⟨w,_,vw⟩ := lr v (tx x hx v vx)
        exact (ih v vx w vw).symm ▸ (edge vw p).mp vx
      · intro vy
        obtain_dep ⟨w,_,wv⟩ := rl v (ty y hy v vy)
        have wx := (edge wv p).mpr vy
        exact (ih w wx v wv) ▸ wx
  have eq := Z.1.eq_of_same_members X Y fun v => ⟨fun h => by
    obtain_dep ⟨w,hw,e⟩ := lr v h
    exact (same v w e).symm ▸ hw,
    fun h => by
      obtain_dep ⟨w,hw,e⟩ := rl v h
      exact (same w v e) ▸ hw⟩
  subst Y
  obtain_dep ⟨cd,rs⟩ := smem_unique_l I Z.1 m m'
  refine ⟨rfl,cd,rs,?_⟩
  intro i hi f g fi gi
  obtain_dep ⟨e,A,T,eQ,eQ',tm⟩ := row i hi
  have ff := (a.elementary i β f e A T c X R fi eQ mc tm.1 m.1).1.1
  have gg := (b.elementary i β g e A T d X S gi eQ' md tm.1 m'.1).1.1
  apply (fn0_of_function_l k ff).ext_l Z.1 (fn0_of_function_l k gg)
  intro s hs
  obtain_dep ⟨v,_,sv⟩ := ff.2.2 s hs
  obtain_dep ⟨w,_,sw⟩ := gg.2.2 s hs
  have e := same v w ⟨i,f,g,s,hi,fi,gi,sv,sw⟩
  exact ⟨v,sv,e.symm ▸ sw⟩

end YesMetaZFC.SetTheory.Pmax
