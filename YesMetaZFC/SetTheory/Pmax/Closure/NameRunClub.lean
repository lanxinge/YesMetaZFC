import YesMetaZFC.SetTheory.Pmax.Closure.NameRunImage
import YesMetaZFC.SetTheory.Pmax.Closure.CountableBound

/-! # 全长名称运行的实际高度图和闭点俱乐部 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

variable (k₀ : M.Models KP) in
set_predicate Cl_name_height_at_d / cl_name_height_at_m (ω F i κ) in M using k₀,k₀.1 :=
  ⟪∃ p e D J a, Cl_name_read_d(F,i,p,e) ∧ Cl_name_coords_d(ω,p,D,J,a,κ)⟫

/-- 同一条件码的两份原生坐标记录确定同一个内部高度。 -/
theorem Co_prepared_q_d.name_height_unique_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    {w p D J a η D' J' a' η' : W[Q.src,Q.R].Domain}
    (h : Cl_name_coords_d w p D J a η) (h' : Cl_name_coords_d w p D' J' a' η') :
    η = η' := by
  let e : W[Q.src,Q.R].Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have h₀ := (cl_name_coords_image_l K Q.kpD e ei full).mp h
  have h₁ := (cl_name_coords_image_l K Q.kpD e ei full).mp h'
  have d : e D = e D' := congrFun (rt_tuple_inj_l h₀.1 h₁.1) 0
  have height : Cl_upper_height_d (e D') (e w) (e η) := d ▸ h₀.2
  exact ei (cl_upper_height_unique_l Z height h₁.2)

/-- 从原生运行的实值收集实际高度图。每个高度低于准备行的 Hartogs 高度。 -/
theorem Co_prepared_q_d.name_height_graph_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    {ρ : Env W[Q.src,Q.R] 10} (ew : ρ.bound 0 = Q.w)
    {F : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k) :
    ∃ h : W[Q.src,Q.R].Domain, Fn0_d Q.k Q.k h ∧
      (∀ i η, Rd_entry_d i η h ↔ W[Q.src,Q.R].mem i Q.k ∧ Cl_name_height_at_d Q.w F i η) ∧
      ∀ i η, Rd_entry_d i η h → W[Q.src,Q.R].mem i η := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  obtain_dep ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  have unique {i η η' : W.Domain} (h : Cl_name_height_at_d Q.w F i η)
      (h' : Cl_name_height_at_d Q.w F i η') : η = η' := by
    obtain_dep ⟨p,a,D,J,b,⟨r,ir,tag⟩,h⟩ := h
    obtain_dep ⟨p',a',D',J',b',⟨r',ir',tag'⟩,h'⟩ := h'
    have eq := run.1.2.1.2 i r r' ir ir'
    obtain ⟨rfl,_⟩ := kpair_injective_l W (eq ▸ tag) tag'
    exact Q.name_height_unique_l CM h h'
  have existsAt i (ik : W.mem i Q.k) : ∃ η, W.mem i η ∧ W.mem η Q.k ∧ Cl_name_height_at_d Q.w F i η := by
    obtain_dep ⟨r,ir⟩ := (run.1.2.2 i).mp ik
    obtain_dep ⟨_,_,_,p,a,D,J,b,η,_,tag,pH,_,coords,hi,_⟩ := cl_name_run_at_l k run ir
    have h := (cl_name_coords_image_l K k e ei full).mp (ew ▸ coords)
    change Cl_name_coords_d Q.w.val p.val D.val J.val b.val η.val at h
    rw [Q.omega_eq] at h
    obtain_dep ⟨C,cD,f,fD,cover⟩ := (Q.name_counted_iff_l CM p).mp (ew ▸ pH)
    have dc := Rt_tuple_d.members_l h.1 cover.1 cover.2.1 0
    have ec := cover.1 D.val dc η.val h.2.1
    have count : Kh_counted_in_d Q.D ω η.val := ⟨C,cD,f,fD,cover.1,ec,cover.2.2⟩
    exact_pack ⟨η,hi,mem.mp (co_counted_below_height_l CM P h.2.2.2.1 count),
      p,a,D,J,b,⟨r,ir,tag⟩,ew ▸ coords⟩
  let φ : BinarySchema 2 := {
    code := closedₛ[cl_name_height_at_m_freeClosed _ _ _ _ rfl rfl rfl rfl] cl_name_height_at_m (.bound 2) (.bound 3) (.bound 1) .newest }
  let σ : Env W 2 := ⟨Fin.cases Q.w (fun _ => F),fun _ => F⟩
  have sat i η : φ.denote σ i η ↔ Cl_name_height_at_d Q.w F i η := readₛ cl_name_height_at_sat_l k ..
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  obtain_dep ⟨h,V,fn,valid⟩ := co_branch_uniform_l k lim Q.circle.branch φ σ Q.k (fun _ h => h) (by
    intro i ik
    obtain_dep ⟨η,_,_,shape⟩ := existsAt i ik
    exact ⟨η,(sat i η).mpr shape⟩)
  have fn' : Fn0_d Q.k Q.k h := fn.retarget_l fun i η iη => by
    obtain_dep ⟨ξ,_,ξk,shape⟩ := existsAt i (fn.bound_l iη).1
    exact unique shape ((sat i η).mp (valid i η iη)) ▸ ξk
  have read i η : Rd_entry_d i η h ↔ W.mem i Q.k ∧ Cl_name_height_at_d Q.w F i η := by
    refine ⟨fun h => ⟨(fn.bound_l h).1,(sat i η).mp (valid i η h)⟩,fun ⟨ik,s⟩ => ?_⟩
    obtain_dep ⟨ξ,_,iξ⟩ := fn.2.1 i ik
    exact unique ((sat i ξ).mp (valid i ξ iξ)) s ▸ iξ
  refine ⟨h,fn',read,fun i η iη => ?_⟩
  obtain_dep ⟨ξ,ix,_,shape⟩ := existsAt i (fn.bound_l iη).1
  exact unique shape ((read i η).mp iη).2 ▸ ix

/-- V4 在原准备行内形成实际闭无界集。该集合上的到期判据使用 β 自身，
    并从同一运行的保存档案中读出指定旧正集的末像。 -/
theorem Co_prepared_q_d.name_run_club_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) {ρ : Env W[Q.src,Q.R] 10}
    (ew : ρ.bound 0 = Q.w) {F : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k) :
    ∃ B C : W[Q.src,Q.R].Domain, Fn0_d Q.k Q.k B ∧
      (∀ i η, Rd_entry_d i η B ↔ W[Q.src,Q.R].mem i Q.k ∧ Cl_name_height_at_d Q.w F i η) ∧
      (∀ i η, Rd_entry_d i η B → W[Q.src,Q.R].mem i η) ∧ Oc_club_d Q.k C ∧
      (∀ β, W[Q.src,Q.R].mem β C ↔ W[Q.src,Q.R].mem β Q.k ∧ W[Q.src,Q.R].IsLimitOrdinal β ∧
        ∀ i η, W[Q.src,Q.R].mem i β → Rd_entry_d i η B → W[Q.src,Q.R].mem η β) ∧
      ∀ β r p e D J a η, W[Q.src,Q.R].mem β C → Rd_entry_d β r F →
        KPair_d (W[Q.src,Q.R]) r p e → Cl_name_coords_d Q.w p D J a η →
        ∀ i q b, W[Q.src,Q.R].mem i β →
          Cl_name_tape_request_d Q.w (ρ.bound 8) F β i q b →
          Cl_name_hit_d Q.w (ρ.bound 2) β D J a η q b := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have nω : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have wκ := cl_omega_below_hartogs_l k Q.omega Q.height
  obtain_dep ⟨B,hf,read,high⟩ := Q.name_height_graph_l CM ew run
  obtain_dep ⟨C,club,exactC⟩ := cl_function_club_l k sep Q.omega wκ lim
    (fun iκ fn => cl_countable_bound_inside_l Z k sep Q.circle.choice e ei full Q.omega nω Q.height iκ fn) hf
  refine_pack ⟨B,C,hf,read,high,club,exactC,?_⟩
  intro β r p a D J b η βC βr tag shape i q c iβ task
  obtain_dep ⟨G,cut,_,p',a',D',J',b',η',_,tag',_,_,shape',_,_,_,_,_,_,law⟩ :=
    cl_name_run_at_l k run βr
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W tag tag'
  obtain_dep ⟨βκ,bl,closed⟩ := (exactC β).mp βC
  obtain_dep ⟨δ,_,height,schedule⟩ := law bl
  have get (j : W.Domain) (jβ : W.mem j β) (ν : W.Domain) :
      Rd_entry_d j ν B ↔ Cl_name_height_at_d Q.w G j ν := by
    constructor
    · intro jν
      obtain_dep ⟨p,a,D,J,b,⟨s,js,tag⟩,c⟩ := ((read j ν).mp jν).2
      exact_pack ⟨p,a,D,J,b,⟨s,(cut.2 j s).mpr ⟨jβ,js⟩,tag⟩,c⟩
    · rintro ⟨p,a,D,J,b,⟨s,js,tag⟩,c⟩
      exact (read j ν).mpr ⟨lim.1.transitive β βκ j jβ,p,a,D,J,b,⟨s,((cut.2 j s).mp js).2,tag⟩,c⟩
  have hd : δ = β := k.1.eq_of_same_members _ _ fun y => by
    constructor
    · intro yd
      obtain_dep ⟨j,jβ,p,a,D,J,b,ν,src,c,yν⟩ := (height y).mp yd
      have jν := (get j jβ ν).mpr ⟨p,a,D,J,b,src,ew ▸ c⟩
      exact bl.1.transitive ν (closed j ν jβ jν) y yν
    · intro yβ
      obtain_dep ⟨ν,_,yν⟩ := hf.2.1 y (lim.1.transitive β βκ y yβ)
      obtain_dep ⟨p,a,D,J,b,src,c⟩ := (get y yβ ν).mp yν
      exact (height y).mpr ⟨y,yβ,p,a,D,J,b,ν,src,ew.symm ▸ c,high y ν yν⟩
  have old : Cl_name_tape_request_d (ρ.bound 0) (ρ.bound 8) G δ i q c := by
    obtain_dep ⟨n,nw,t,U,s,ts,tU,βU,⟨g,ig,tag⟩,nc⟩ := task
    exact_pack ⟨n,ew.symm ▸ nw,t,U,s,ts,tU,hd.symm ▸ βU,⟨g,(cut.2 i g).mpr ⟨iβ,ig⟩,tag⟩,nc⟩
  have hit := schedule i q c old
  have same := rt_tuple_inj_l shape'.1 shape.1
  have eD : D' = D := congrFun same 0
  have eJ : J' = J := congrFun same 1
  have eb : b' = b := congrFun same 2
  have eη := Q.name_height_unique_l CM (ew ▸ shape') shape
  rw [ew,hd,eD,eJ,eb,eη] at hit
  exact hit

/-- 在工作模型内从实际俱乐部截取指定界以上的俱乐部尾段。 -/
theorem cl_name_tail_club_l (k : M.Models KP) {κ C γ : M.Domain}
    (lim : M.IsLimitOrdinal κ) (club : Oc_club_d κ C) (γκ : M.mem γ κ) :
    ∃ D, Oc_club_d κ D ∧ ∀ β, M.mem β D ↔ M.mem β C ∧ M.mem γ β := by
  obtain_dep ⟨T,_,tail⟩ := oc_tail_club_l k lim γκ
  obtain_dep ⟨D,cap⟩ := KP.intersection_exists_d k C T
  have hD : Oc_club_d κ D := by
    refine ⟨⟨fun β h => club.1.1 β ((cap β).mp h).1,?_⟩,?_⟩
    · intro β βκ acc
      obtain_dep ⟨ξ,ξβ,ξD⟩ := acc.1
      have cc : Oc_acc_d C β := ⟨⟨ξ,ξβ,((cap ξ).mp ξD).1⟩,fun x xb => by
        obtain_dep ⟨j,jb,xj,jD⟩ := acc.2 x xb
        exact ⟨j,jb,xj,((cap j).mp jD).1⟩⟩
      have gx := ((tail ξ).mp ((cap ξ).mp ξD).2).2
      exact (cap β).mpr ⟨club.1.2 β βκ cc,(tail β).mpr ⟨βκ,(lim.1.mem βκ).transitive ξ ξβ γ gx⟩⟩
    · intro x xκ
      obtain_dep ⟨α,αC,γα⟩ := club.2 γ γκ
      rcases lim.1.wellOrder.linear.compare x xκ α (club.1.1 α αC) with same | xa | ax
      · obtain_dep ⟨β,βC,αβ⟩ := club.2 α (club.1.1 α αC)
        have βκ := club.1.1 β βC
        exact ⟨β,(cap β).mpr ⟨βC,(tail β).mpr ⟨βκ,(lim.1.mem βκ).transitive α αβ γ γα⟩⟩,
          (k.1.eq_of_same_members x α same).symm ▸ αβ⟩
      · exact ⟨α,(cap α).mpr ⟨αC,(tail α).mpr ⟨club.1.1 α αC,γα⟩⟩,xa⟩
      · obtain_dep ⟨β,βC,xβ⟩ := club.2 x xκ
        have βκ := club.1.1 β βC
        have αβ := (lim.1.mem βκ).transitive x xβ α ax
        exact ⟨β,(cap β).mpr ⟨βC,(tail β).mpr ⟨βκ,(lim.1.mem βκ).transitive α αβ γ γα⟩⟩,xβ⟩
  exact ⟨D,hD,fun β => (cap β).trans ⟨fun ⟨bC,bT⟩ => ⟨bC,((tail β).mp bT).2⟩,
    fun ⟨bC,gb⟩ => ⟨bC,(tail β).mpr ⟨club.1.1 β bC,gb⟩⟩⟩⟩

/-- 截去一个有界初段后，平稳集在给定俱乐部上仍有命中。 -/
theorem cl_name_stationary_above_l (k : M.Models KP) {κ C U γ : M.Domain}
    (lim : M.IsLimitOrdinal κ) (club : Oc_club_d κ C) (stat : Oc_stationary_d κ U)
    (γκ : M.mem γ κ) : ∃ β, M.mem β C ∧ M.mem β U ∧ M.mem γ β := by
  obtain_dep ⟨D,hD,cap⟩ := cl_name_tail_club_l k lim club γκ
  obtain_dep ⟨β,βU,βD⟩ := stat.2 D hD
  obtain ⟨βC,gβ⟩ := (cap β).mp βD
  exact ⟨β,βC,βU,gβ⟩

/-- 对该运行中任意旧枚举项，同一准备行中的每个有界初段之后都有 V4 命中见证。
    命中读出的像使用当时条件保存的实际原根腿。 -/
theorem Co_prepared_q_d.name_run_appointment_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) {ρ : Env W[Q.src,Q.R] 10}
    (ew : ρ.bound 0 = Q.w) {F L T : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k)
    (prod : M.IsCartesianProduct I L.val Q.k.val ω) (sched : Fn0_d L T (ρ.bound 8))
    (stat : ∀ j U, Rd_entry_d j U (ρ.bound 8) → Oc_stationary_d Q.k U) :
    ∃ B C : W[Q.src,Q.R].Domain, Fn0_d Q.k Q.k B ∧
      (∀ i η, Rd_entry_d i η B ↔ W[Q.src,Q.R].mem i Q.k ∧ Cl_name_height_at_d Q.w F i η) ∧
      Oc_club_d Q.k C ∧
      (∀ β, W[Q.src,Q.R].mem β C ↔ W[Q.src,Q.R].mem β Q.k ∧ W[Q.src,Q.R].IsLimitOrdinal β ∧
        ∀ i η, W[Q.src,Q.R].mem i β → Rd_entry_d i η B → W[Q.src,Q.R].mem η β) ∧
      ∀ i p e n b γ, W[Q.src,Q.R].mem i Q.k → W[Q.src,Q.R].mem n Q.w → Cl_name_read_d F i p e →
        Rd_entry_d n b e → W[Q.src,Q.R].mem γ Q.k →
        ∃ β r P e' D J a η, W[Q.src,Q.R].mem β C ∧ W[Q.src,Q.R].mem γ β ∧ W[Q.src,Q.R].mem i β ∧
          Rd_entry_d β r F ∧ KPair_d (W[Q.src,Q.R]) r P e' ∧ Cl_name_coords_d Q.w P D J a η ∧
          Cl_name_hit_d Q.w (ρ.bound 2) β D J a η p b := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  obtain_dep ⟨B,C,hf,hr,_,club,exactC,hit⟩ := Q.name_run_club_l CM hw ew run
  refine_pack ⟨B,C,hf,hr,club,exactC,?_⟩
  intro i p a n b γ ik nw ipa nb γk
  obtain_dep ⟨t,tag⟩ := (kp_pair_l k).total i n
  have nω : M.mem n.val Q.w.val := mem.mpr nw
  rw [Q.omega_eq] at nω
  have tl := mem.mp ((prod t.val).mpr ⟨i.val,mem.mpr ik,n.val,nω,image_kpair_l e full tag⟩)
  obtain_dep ⟨U,_,tU⟩ := sched.2.1 t tl
  have above : ∃ β, W.mem β C ∧ W.mem β U ∧ W.mem γ β ∧ W.mem i β := by
    have st := stat t U tU
    rcases lim.1.wellOrder.linear.compare i ik γ γk with same | ig | gi
    · obtain_dep ⟨β,βC,βU,gβ⟩ := cl_name_stationary_above_l k lim club st γk
      exact ⟨β,βC,βU,gβ,(k.1.eq_of_same_members i γ same).symm ▸ gβ⟩
    · obtain_dep ⟨β,βC,βU,gβ⟩ := cl_name_stationary_above_l k lim club st γk
      exact ⟨β,βC,βU,gβ,(lim.1.mem (club.1.1 β βC)).transitive γ gβ i ig⟩
    · obtain_dep ⟨β,βC,βU,iβ⟩ := cl_name_stationary_above_l k lim club st ik
      exact ⟨β,βC,βU,(lim.1.mem (club.1.1 β βC)).transitive i iβ γ gi,iβ⟩
  obtain_dep ⟨β,βC,βU,gβ,iβ⟩ := above
  obtain ⟨r,βr⟩ := (run.1.2.2 β).mp (club.1.1 β βC)
  obtain_dep ⟨_,_,_,P,a',D,J,b',η,_,tag',_,_,shape,_⟩ := cl_name_run_at_l k run βr
  have coords : Cl_name_coords_d Q.w P D J b' η := ew ▸ shape
  exact_pack ⟨β,r,P,a',D,J,b',η,βC,gβ,iβ,βr,tag',coords,
    hit β r P a' D J b' η βC βr tag' coords i p b iβ ⟨n,nw,t,U,a,tag,tU,βU,ipa,nb⟩⟩

end YesMetaZFC.SetTheory.Pmax
