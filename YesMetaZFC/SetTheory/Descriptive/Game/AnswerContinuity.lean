import YesMetaZFC.SetTheory.Descriptive.Game.Alternating
import YesMetaZFC.SetTheory.Descriptive.Game.ADPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # 交替实数博弈的应答映射

在实际内部对局中取第一个不同的坐标。同一策略不可能首先写出不同
的数字，故首个分歧必出现在对手的回合。先手的应答还能多固定一位。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Alt_same_d / alt_same_m (n x y) in M :=
  ⟪∀ i ∈ n, ∀ v, Rd_entry_d(i,v,x) → Rd_entry_d(i,v,y)⟫

theoremₛ Alt_same_d.prefix_l {n X s x y} (fs : M.IsSetFunctionFromTo I s n X)
    (sub : M.MemberSubset s x) (h : Alt_same_d n x y) : M.MemberSubset s y := by
  intro p hp
  obtain ⟨i,v,pair⟩ := fs.1.1 p hp
  obtain ⟨q,pair',hq⟩ := h i (fs.input_mem_of_pairMember ⟨p,pair,hp⟩) v ⟨p,pair,sub p hp⟩
  exact kpair_unique_l M hZF.1 pair' pair ▸ hq

theoremₛ Alt_same_d.of_prefix_l {n X s x y} (fs : M.IsSetFunctionFromTo I s n X) (fx : M.IsSetFunction I x)
    (sx : M.MemberSubset s x) (sy : M.MemberSubset s y) : Alt_same_d n x y := by
  intro i hi v iv
  obtain ⟨p,pair,hp⟩ := ((ds_restrict_iff_l I fs fx).mpr sx).2 i v |>.mpr ⟨hi,iv⟩
  exact ⟨p,pair,sy p hp⟩

variable {ω B F E V L R r w w' : M.Domain} (base : Alt_base_d I ω B F E V L R)
include base

theoremₛ Alt_base_d.agree_l {b : Bool} (hr : M.mem r B) (hw : M.mem w B) (hw' : M.mem w' B)
    (h : Gs_follows_d b ω F E V r w) (h' : Gs_follows_d b ω F E V r w')
    {n} (ord : M.IsOrdinal n) (hn : M.MemberSubset n ω)
    (same : ∀ i, M.mem i n → ¬ Gs_turn_d b V i → ∀ v, Rd_entry_d i v w → Rd_entry_d i v w') :
    Alt_same_d n w w' := by
  have kp := ZF.modelsKP hZF
  have clock := base.baire.1
  have fw := (base.baire.2 w).mp hw
  have fw' := (base.baire.2 w').mp hw'
  have fr := (base.baire.2 r).mp hr
  letₛ D := ⟪i ∈ n | ∃ v, Rd_entry_d(i,v,w) ∧ ¬ Rd_entry_d(i,v,w')⟫
  intro j hj a ja
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,hi,first⟩ := KP.mem_minimal_exists_d kp ⟨j,(hD j).mpr ⟨hj,a,ja,bad⟩⟩
  obtain ⟨hin,v,iv,miss⟩ := (hD i).mp hi
  have turn : Gs_turn_d b V i := Classical.byContradiction fun notOwn => miss (same i hin notOwn v iv)
  have iw := hn i hin
  obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I hZF clock fw iw
  have sub := (ds_restrict_iff_l I fs fw.1).mp cut
  have hs := (base.space s).mpr ⟨i,iw,fs⟩
  have prev : Alt_same_d i w w' := fun k hk x kx => Classical.byContradiction fun neg =>
    first k ((hD k).mpr ⟨ord.transitive i hin k hk,x,kx,neg⟩) hk
  have fn := fn0_of_function_l kp fs
  obtain ⟨u,hu,iu⟩ := fw'.2.2 i iw
  obtain ⟨d,_,sd,dv⟩ := h i iw turn s hs fn sub v (fw.output_mem_of_pairMember iv) iv
  obtain ⟨e,_,se,eu⟩ := h' i iw turn s hs fn (prev.prefix_l hZF fs sub) u hu iu
  have eq := base.number.1.1.2 s e d se sd
  subst e
  exact miss (fr.1.2 d u v eu dv ▸ iu)

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω B F E V L R r u v u' v' : M.Domain} (base : Alt_base_d I ω B F E V L R)
include base

private theoremₛ Alt_base_d.output_l {b : Bool} {w w' i a}
    (hr : M.mem r B) (hw : M.mem w B) (hw' : M.mem w' B)
    (h : Gs_follows_d b ω F E V r w) (h' : Gs_follows_d b ω F E V r w')
    (hi : M.mem i ω) (turn : Gs_turn_d b V i)
    (same : ∀ j, M.mem j i → ¬ Gs_turn_d b V j → ∀ v, Rd_entry_d j v w → Rd_entry_d j v w')
    (ia : Rd_entry_d i a w) : Rd_entry_d i a w' := by
  have clock := base.baire.1
  have kp := ZF.modelsKP hZF
  obtain ⟨n,succ,hn⟩ := clock.1.2 i hi
  refine base.agree_l hZF hr hw hw' h h' (clock.members_areOrdinals kp n hn)
    (clock.transitive kp n hn) ?_ i succ.predecessor_mem a ia
  intro j hj neg
  rcases (succ j).mp hj with ji | eq
  · exact same j ji neg
  · have e := hZF.1.eq_of_same_members j i eq
    exact (neg (e.symm ▸ turn)).elim

omit base in
private theoremₛ alt_flip_l {I : kpair_convention_l.Interpretation M} {A w w' x y n j v}
    (fn : M.IsSetFunction I A) (a : Re_d I A w x) (b : Re_d I A w' y)
    (nj : M.PairMember I n j A) (same : ∀ z, M.PairMember I n z x → M.PairMember I n z y)
    (jv : M.PairMember I j v w) : M.PairMember I j v w' := by
  obtain ⟨k,nk,kv⟩ := (b.2 n v).mp (same v ((a.2 n v).mpr ⟨j,nj,jv⟩))
  exact fn.2 n k j nk nj ▸ kv

theoremₛ Alt_base_d.left_at_l (hr : M.mem r B)
    (h : Alt_reply_d I true ω B F E V L R r u v) (h' : Alt_reply_d I true ω B F E V L R r u' v')
    {n} (same : Alt_same_d n v v') : ∀ a, Rd_entry_d n a u → Rd_entry_d n a u' := by
  have c := base.clock
  have kp := ZF.modelsKP hZF
  have hw := base.baire.1
  obtain ⟨w,real,l,r₁,play⟩ := h
  obtain ⟨w',real',l',r₂,play'⟩ := h'
  intro a na
  obtain ⟨i,ni,ia⟩ := (l.2 n a).mp na
  have hi := c.first.1.output_mem_of_pairMember ni
  refine (l'.2 n a).mpr ⟨i,ni,base.output_l hZF hr real real' play play' hi
    ((base.turns i).mpr ⟨hi,c.even_l hZF hw n i ni⟩) ?_ ia⟩
  intro j ji opp
  have hj := hw.transitive kp i hi j ji
  rcases c.cover_l hZF hw j hj with ⟨m,mj⟩ | ⟨m,mj⟩
  · exact (opp ((base.turns j).mpr ⟨hj,c.even_l hZF hw m j mj⟩)).elim
  · have mn : M.mem m n := by
      rcases (hw.isOrdinal kp).compare_eq_l hZF.1 (c.second.1.input_mem_of_pairMember mj)
        (c.first.1.input_mem_of_pairMember ni) with eq | lt | gt
      · subst m
        exact (KP.mem_irrefl_d kp i ((hw.members_areOrdinals kp i hi).transitive j ji i
          (c.same n i j ni mj).predecessor_mem)).elim
      · exact lt
      · obtain ⟨k,hk,nk⟩ := c.second.1.2.2 n (c.first.1.input_mem_of_pairMember ni)
        obtain ⟨t,ht,mt⟩ := c.first.1.2.2 m (c.second.1.input_mem_of_pairMember mj)
        have kt := c.earlier n m k t gt nk mt
        have tj := (c.same m t j mt mj).predecessor_mem
        have it := (hw.members_areOrdinals kp t ht).transitive k kt i (c.same n i k ni nk).predecessor_mem
        have ij := (hw.members_areOrdinals kp j hj).transitive t tj i it
        exact (KP.mem_irrefl_d kp i ((hw.members_areOrdinals kp i hi).transitive j ji i ij)).elim
    exact fun z jz => alt_flip_l c.second.1.1 r₁ r₂ mj (same m mn) jz

theoremₛ Alt_base_d.right_same_l (hr : M.mem r B)
    (h : Alt_reply_d I false ω B F E V L R r u v) (h' : Alt_reply_d I false ω B F E V L R r u' v')
    {n} (ord : M.IsOrdinal n) (same : Alt_same_d n u u') : Alt_same_d n v v' := by
  have c := base.clock
  have kp := ZF.modelsKP hZF
  have hw := base.baire.1
  obtain ⟨w,real,l,r₁,play⟩ := h
  obtain ⟨w',real',l',r₂,play'⟩ := h'
  intro k kn a ka
  obtain ⟨i,ki,ia⟩ := (r₁.2 k a).mp ka
  have hi := c.second.1.output_mem_of_pairMember ki
  refine (r₂.2 k a).mpr ⟨i,ki,base.output_l hZF hr real real' play play' hi
    (fun h => c.odd_l hZF hw k i ki ((base.turns i).mp h).2) ?_ ia⟩
  intro j ji opp
  have hj := hw.transitive kp i hi j ji
  rcases c.cover_l hZF hw j hj with ⟨m,mj⟩ | ⟨m,mj⟩
  · have mn : M.mem m n := by
      rcases (hw.isOrdinal kp).compare_eq_l hZF.1 (c.first.1.input_mem_of_pairMember mj)
        (c.second.1.input_mem_of_pairMember ki) with eq | lt | gt
      · exact eq.symm ▸ kn
      · exact ord.transitive k kn m lt
      · exact (KP.mem_irrefl_d kp i ((hw.members_areOrdinals kp i hi).transitive j ji i
          (c.earlier k m i j gt ki mj))).elim
    exact fun z jz => alt_flip_l c.first.1.1 l l' mj (same m mn) jz
  · exact (opp (fun h => c.odd_l hZF hw m j mj ((base.turns j).mp h).2)).elim

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable (J : kpair_convention_l.Interpretation M) (b : Bool) in
/-- 统一为输入在前、应答在后。 -/
set_predicate Alt_map_d / alt_map_m (ω B F E V L R r x y) in M using J :=
  ⟪if b then alt_reply_sat_l[true] (ω,B,F,E,V,L,R,r,y,x) else
    alt_reply_sat_l[false] (ω,B,F,E,V,L,R,r,x,y)⟫

set_predicate Alt_lip_d / alt_lip_m (ω f) in M :=
  ⟪∀ x y u v, Rd_entry_d(x,y,f) → Rd_entry_d(u,v,f) →
    ∀ n ∈ ω, Alt_same_d(n,x,u) → Alt_same_d(n,y,v)⟫

set_predicate Alt_gain_d / alt_gain_m (ω f) in M :=
  ⟪∀ x y u v, Rd_entry_d(x,y,f) → Rd_entry_d(u,v,f) →
    ∀ n ∈ ω, Alt_same_d(n,x,u) → ∀ a, Rd_entry_d(n,a,y) → Rd_entry_d(n,a,v)⟫

variable {ω B F E V L R r : M.Domain} (base : Alt_base_d I ω B F E V L R)
include base

theoremₛ Alt_base_d.map_same_l {b} (hr : M.mem r B) {x y u v}
    (a : Alt_map_d I b ω B F E V L R r x y) (c : Alt_map_d I b ω B F E V L R r u v)
    {n} (ord : M.IsOrdinal n) (same : Alt_same_d n x u) : Alt_same_d n y v := by
  cases b with
  | true => exact fun i hi => base.left_at_l hZF hr a c (fun j hj => same j (ord.transitive i hi j hj))
  | false => exact base.right_same_l hZF hr a c ord same

theoremₛ Alt_base_d.map_unique_l {b} (hr : M.mem r B) {x y v} (hy : M.mem y B) (hv : M.mem v B)
    (a : Alt_map_d I b ω B F E V L R r x y) (c : Alt_map_d I b ω B F E V L R r x v) : y = v := by
  have kp := ZF.modelsKP hZF
  have fy := fn0_of_function_l kp ((base.baire.2 y).mp hy)
  have fv := fn0_of_function_l kp ((base.baire.2 v).mp hv)
  apply fy.ext_l hZF.1 fv
  intro i hi
  obtain ⟨z,_,iz⟩ := fy.2.1 i hi
  exact ⟨z,iz,base.map_same_l hZF hr a c (base.baire.1.isOrdinal kp) (fun _ _ _ h => h) i hi z iz⟩

theoremₛ Alt_base_d.response_l (b : Bool) (hr : M.mem r B) :
    ∃ f, M.IsSetFunctionFromTo I f B B ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x B ∧ M.mem y B ∧ Alt_map_d I b ω B F E V L R r x y) ∧
      Alt_lip_d ω f ∧ (b = true → Alt_gain_d ω f) ∧ Cont_d I F B f := by
  obtainₛ (point) f,fn,graph := ⟪x ∈ B ↦ y ∈ B |
    y ∈ B ∧ Alt_map_d[b] (ω,B,F,E,V,L,R,r,x,y)⟫ using I
  case total =>
    intro x hx
    have exists' : ∃ y, M.mem y B ∧ Alt_map_d I b ω B F E V L R r x y := by
      cases b
      · exact base.second_l hZF hr hx
      · exact base.first_l hZF hr hx
    obtain ⟨y,hy,h⟩ := exists'
    exact ⟨y,hy,h⟩
  case unique => exact fun _ _ _ _ hy hz => base.map_unique_l hZF hr hy.1 hz.1 hy.2 hz.2
  have lip : Alt_lip_d ω f := fun x y u v xy uv n hn same => base.map_same_l hZF hr
    ((graph x y).mp xy).2.2 ((graph u v).mp uv).2.2 (base.baire.1.members_areOrdinals (ZF.modelsKP hZF) n hn) same
  refine ⟨f,fn,graph,lip,?_,fn,?_⟩
  · rintro rfl x y u v xy uv n _ same
    exact base.left_at_l hZF hr ((graph x y).mp xy).2.2 ((graph u v).mp uv).2.2 same
  · intro x y s xy hs sy
    obtain ⟨n,hn,fs⟩ := (base.space s).mp hs
    have fx := (base.baire.2 x).mp (fn.input_mem_of_pairMember xy)
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I hZF base.baire.1 fx hn
    have tx := (ds_restrict_iff_l I ft fx.1).mp cut
    refine ⟨t,(base.space t).mpr ⟨n,hn,ft⟩,tx,fun u v uv tu => ?_⟩
    exact (lip x y u v xy uv n hn (Alt_same_d.of_prefix_l hZF ft fx.1 tx tu)).prefix_l hZF fs sy

end YesMetaZFC.SetTheory.Descriptive
