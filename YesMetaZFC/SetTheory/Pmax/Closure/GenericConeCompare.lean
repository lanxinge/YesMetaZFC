import YesMetaZFC.SetTheory.Pmax.Closure.GenericTerminalRank

/-! # 同一共尾标记上的传递末行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Co_cone_shared_d / co_cone_shared_m (B C D x y) in M using Z.1 :=
  ⟪∃ i ∈ B, ∃ f, ∃ g, ∃ u, rd_entry0_sat_l(i,f,C) ∧ rd_entry0_sat_l(i,g,D) ∧
    rd_entry0_sat_l(u,x,f) ∧ rd_entry0_sat_l(u,y,g)⟫

private set_predicate Co_cone_fixed_d / co_cone_fixed_m (B C D x) in M using Z.1 :=
  ⟪∀ y, co_cone_shared_sat_l(B,C,D,x,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- 共尾标记行中的实际包含与过渡图限制迫使两份传递极限在共同代表上逐点相等。 -/
theorem co_cone_shared_fixed_l
    {ω Ω B T Q F T' Q' F' d X R e Y S C D : M.Domain}
    (hw : M.IsOmega ω) (p : It_diagram_d I ω Ω T Q F) (q : It_diagram_d I ω Ω T' Q' F')
    (pLin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T)
    (qLin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T')
    (cp : It_cone_d I ω Ω Q F d X R C) (cq : It_cone_d I ω Ω Q' F' e Y S D)
    (sx : Smem_d I d X R) (sy : Smem_d I e Y S) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (sub : M.MemberSubset B Ω)
    (cof : ∀ i, M.mem i Ω → ∃ k, M.mem k B ∧ M.mem i k)
    (nested : ∀ i, M.mem i B → ∀ c U L c' V W, Rd_entry_d i c Q → Rd_entry_d i c' Q' →
      Smdl_d I c U L → Smdl_d I c' V W → M.TransitiveSet U ∧ Smem_d I c U L ∧
        Smem_d I c' V W ∧ M.MemberSubset U V)
    (join : ∀ i j, M.mem i B → M.mem j B →
      ∃ k, M.mem k B ∧ ∃ f g f' g', It_map_d F i k f ∧ It_map_d F j k g ∧
        It_map_d F' i k f' ∧ It_map_d F' j k g' ∧
        (∀ x y, Rd_entry_d x y f → Rd_entry_d x y f') ∧ (∀ x y, Rd_entry_d x y g → Rd_entry_d x y g')) :
    M.MemberSubset X Y ∧
    (∀ i, M.mem i B → ∀ f g u x y, Rd_entry_d i f C → Rd_entry_d i g D →
      Rd_entry_d u x f → Rd_entry_d u y g → x = y) ∧
    (∀ x, M.mem x X → ∃ i, M.mem i B ∧ ∃ f a, Rd_entry_d i f C ∧ Rd_entry_d a x f) ∧
    ∀ y, M.mem y Y → ∃ i, M.mem i B ∧ ∃ f a, Rd_entry_d i f D ∧ Rd_entry_d a y f := by
  have shift {T Q F d X R C i k f u v a x : M.Domain}
      (dia : It_diagram_d I ω Ω T Q F) (cone : It_cone_d I ω Ω Q F d X R C)
      (ik : It_map_d F i k f) (iu : Rd_entry_d i u C) (kv : Rd_entry_d k v C)
      (ax : Rd_entry_d a x u) : ∃ b, Rd_entry_d a b f ∧ Rd_entry_d b x v := by
    obtain ⟨iΩ,kΩ⟩ := dia.order.bound i k (dia.map_bound_l Z ik)
    obtain ⟨c,U,L,ic,sm⟩ := dia.model_l Z iΩ
    obtain ⟨e,V,W,ke,sn⟩ := dia.model_l Z kΩ
    have start := cone.elementary i u c U L iu ic sm
    have mid := dia.elementary i k f c U L e V W ik ic ke sm sn
    have end₀ := cone.elementary k v e V W kv ke sn
    obtain ⟨b,bV,ab⟩ := mid.1.1.2.2 a (start.1.1.input_mem_of_pairMember ax)
    obtain ⟨x',_,bx⟩ := end₀.1.1.2.2 b bV
    exact ⟨b,ab,start.1.1.1.2 a x' x (cone.commute i k f u v ik iu kv a b x' ab bx) ax ▸ bx⟩
  have cover {T Q F d X R C : M.Domain}
      (dia : It_diagram_d I ω Ω T Q F)
      (lin : ∀ i j, M.mem j Ω → M.mem i j → Rd_entry_d i j T)
      (cone : It_cone_d I ω Ω Q F d X R C) {x} (hx : M.mem x X) :
      ∃ k, M.mem k B ∧ ∃ u a, Rd_entry_d k u C ∧ Rd_entry_d a x u := by
    obtain ⟨i,u,a,iu,ax⟩ := cone.cover x hx
    obtain ⟨k,kB,ik⟩ := cof i ((cone.domain i).mpr ⟨u,iu⟩)
    obtain ⟨v,kv⟩ := (cone.domain k).mp (sub k kB)
    obtain ⟨f,ifk⟩ := dia.map_l Z (lin i k (sub k kB) ik)
    obtain ⟨b,_,bx⟩ := shift dia cone ifk iu kv ax
    exact ⟨k,kB,v,b,kv,bx⟩
  have align {i k f g u v a x y P₀ Q₀}
      (pf : It_map_d F i k f) (qg : It_map_d F' i k g)
      (agree : ∀ x y, Rd_entry_d x y f → Rd_entry_d x y g)
      (iu : Rd_entry_d i u C) (iv : Rd_entry_d i v D)
      (kp : Rd_entry_d k P₀ C) (kq : Rd_entry_d k Q₀ D)
      (ax : Rd_entry_d a x u) (ay : Rd_entry_d a y v) :
      ∃ b, Rd_entry_d b x P₀ ∧ Rd_entry_d b y Q₀ := by
    obtain ⟨b,ab,bx⟩ := shift p cp pf iu kp ax
    obtain ⟨c,ac,cy⟩ := shift q cq qg iv kq ay
    obtain ⟨d,U,L,id,m⟩ := q.model_l Z ((cq.domain i).mpr ⟨v,iv⟩)
    obtain ⟨e,V,W,ke,n⟩ := q.model_l Z ((cq.domain k).mpr ⟨Q₀,kq⟩)
    have em := q.elementary i k g d U L e V W qg id ke m n
    exact ⟨b,bx,(em.1.1.1.2 a b c (agree a b ab) ac).symm ▸ cy⟩
  let ρ : Env M 3 := ⟨fun i => [D,C,B].get i,fun _ => B⟩
  let φ : UnarySchema 3 := {code := closedₛ co_cone_fixed_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat x : φ.denote ρ x ↔ ∀ y, Co_cone_shared_d B C D x y → x = y :=
    readₛ co_cone_fixed_sat_l Z Z (ρ.push x) ..
  have fixed x : ∀ y, Co_cone_shared_d B C D x y → x = y := by
    apply (sat x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x)
    intro x ih
    apply (sat x).mpr
    rintro y ⟨i,iB,u,v,a,iu,iv,ax,ay⟩
    obtain ⟨b,U,L,ib,m⟩ := q.model_l Z (sub i iB)
    have ym := (cq.elementary i v b U L iv ib m).1.1.output_mem_of_pairMember ay
    obtain ⟨c,V,W,ic,n⟩ := p.model_l Z (sub i iB)
    have xm := (cp.elementary i u c V W iu ic n).1.1.output_mem_of_pairMember ax
    apply Z.1.eq_of_same_members x y
    intro z
    constructor
    · intro zx
      obtain ⟨j,jB,u',a',ju',az⟩ := cover p pLin cp (tx x xm z zx)
      obtain ⟨k,kB,f,g,f',g',ik,jk,ik',_,agree,_⟩ := join i j iB jB
      obtain ⟨P₀,kp⟩ := (cp.domain k).mp (sub k kB)
      obtain ⟨Q₀,kq⟩ := (cq.domain k).mp (sub k kB)
      obtain ⟨a,ax,ay⟩ := align ik ik' agree iu iv kp kq ax ay
      obtain ⟨b,_,bz⟩ := shift p cp jk ju' kp az
      obtain ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
      obtain ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
      obtain ⟨_,sm,sn,uv⟩ := nested k kB c U L d V W kc kd m n
      have pm := cp.elementary k P₀ c U L kp kc m
      have qm := cq.elementary k Q₀ d V W kq kd n
      have ba := (Smap_d.member_l I Z hw sm sx pm bz ax).mpr zx
      obtain ⟨w,_,bw⟩ := qm.1.1.2.2 b (uv _ (pm.1.1.input_mem_of_pairMember bz))
      have wy := (Smap_d.member_l I Z hw sn sy qm bw ay).mp ba
      exact ((sat z).mp (ih z zx) w ⟨k,kB,P₀,Q₀,b,kp,kq,bz,bw⟩).symm ▸ wy
    · intro zy
      obtain ⟨j,jB,v',a',jv',az⟩ := cover q qLin cq (ty y ym z zy)
      obtain ⟨k,kB,f,g,f',g',ik,_,ik',jk',agree,_⟩ := join i j iB jB
      obtain ⟨P₀,kp⟩ := (cp.domain k).mp (sub k kB)
      obtain ⟨Q₀,kq⟩ := (cq.domain k).mp (sub k kB)
      obtain ⟨a,ax,ay⟩ := align ik ik' agree iu iv kp kq ax ay
      obtain ⟨b,_,bz⟩ := shift q cq jk' jv' kq az
      obtain ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
      obtain ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
      obtain ⟨tr,sm,sn,_⟩ := nested k kB c U L d V W kc kd m n
      have pm := cp.elementary k P₀ c U L kp kc m
      have qm := cq.elementary k Q₀ d V W kq kd n
      have ba := (Smap_d.member_l I Z hw sn sy qm bz ay).mpr zy
      obtain ⟨w,_,bw⟩ := pm.1.1.2.2 b (tr _ (pm.1.1.input_mem_of_pairMember ax) _ ba)
      have wx := (Smap_d.member_l I Z hw sm sx pm bw ax).mp ba
      exact ((sat w).mp (ih w wx) z ⟨k,kB,P₀,Q₀,b,kp,kq,bw,bz⟩) ▸ wx
  refine ⟨?_,fun i iB f g u x y if₀ ig ux uy => fixed x y ⟨i,iB,f,g,u,if₀,ig,ux,uy⟩,
    fun _ => cover p pLin cp,fun _ => cover q qLin cq⟩
  intro x hx
  obtain ⟨k,kB,f,a,kf,ax⟩ := cover p pLin cp hx
  obtain ⟨g,kg⟩ := (cq.domain k).mp (sub k kB)
  obtain ⟨c,U,L,kc,m⟩ := p.model_l Z (sub k kB)
  obtain ⟨d,V,W,kd,n⟩ := q.model_l Z (sub k kB)
  obtain ⟨_,_,_,uv⟩ := nested k kB c U L d V W kc kd m n
  obtain ⟨y,hy,ay⟩ := (cq.elementary k g d V W kg kd n).1.1.2.2 a
    (uv _ ((cp.elementary k f c U L kf kc m).1.1.input_mem_of_pairMember ax))
  exact (fixed x y ⟨k,kB,f,g,a,kf,kg,ax,ay⟩).symm ▸ hy

end YesMetaZFC.SetTheory.Pmax
