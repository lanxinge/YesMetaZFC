import YesMetaZFC.SetTheory.LargeCardinal.Extender.OmegaClosed
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.CollectionChoice
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 跨源短扩展器的定长列闭性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原地面中长为 τ 的全部实际函数图都在指定传递模型里。 -/
set_predicate Ec_closed_d / ec_closed_m (τ X) in M using Z.1 :=
  ⟪∀ f, Fn0_d(τ,X,f) → f ∈ X⟫

theorem ec_closed_rank_l {η τ W : M.Domain} (reg : M.IsRegularCardinal I η)
    (τbound : M.mem τ η) (rank : V_d I η W) : Ec_closed_d τ W := by
  obtain_dep ⟨i,id⟩ := ZF.exists_identityBijection Z I τ
  have τW := ZF.v_ordinal_mem_l I Z rank τbound
  intro f hf
  obtain_dep ⟨_,_,_,own⟩ := ZF.v_small_function_l Z reg τbound ⟨i,id.1⟩ τW rank
    (fn0_function_l (ZF.modelsKP Z) hf)
  exact own

private set_predicate Ec_tuple_bound_d / ec_tuple_bound_m (ω a β) in M :=
  ⟪∀ p ∈ a, ∃ i ∈ ω, ∃ s ∈ β, kpair0_sat_l(p,i,s)⟫

private theorem ec_tuple_bound_delta_l {d} (ω a β : Term d) : (ec_tuple_bound_m ω a β).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

/-- 所属源中一个长度小于支撑的有限支撑族，整个图落在共同秩段。 -/
theorem ec_indexed_support_l {ω τ κ K Y R L V J A : M.Domain}
    (owner : Ep_source_d I ω κ K Y R) (τL : M.mem τ L) (wL : M.mem ω L)
    (hL : M.IsLimitOrdinal L) (LY : M.mem L Y) (regular : Sc_regular_d Y L)
    (hV : M.mem V Y) (rank : Vr_d Y L V)
    (jY : M.mem J Y) (finite : ∀ a, M.mem a J → ∃ n, M.mem n ω ∧ Fn0_d n L a)
    (aY : M.mem A Y) (fa : Fn0_d τ J A) : M.mem A V := by
  obtain_dep ⟨c,m⟩ := owner.code
  have ht := owner.transitive
  have τY := ht L LY τ τL
  let ρ : Env M 3 := ⟨fun i => [A,J,ω].get i,fun _ => A⟩
  let φ : BinarySchema 3 := {code := closedₛ Formula.existsMem (.bound 3) (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (ec_tuple_bound_m (.bound 5) .newest (.bound 1)))}
  have read i β : φ.denote ρ i β ↔ ∃ a, M.mem a J ∧ Rd_entry_d i a A ∧ Ec_tuple_bound_d ω a β := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,ec_tuple_bound_sat_l Z.1]
    rfl
  obtain_dep ⟨f,fY,ff,fs⟩ := sc_uniform_source_l Z owner.omega ht m owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (ec_tuple_bound_delta_l ..))) ρ
    (Fin.cases aY (Fin.cases jY (Fin.cases owner.omega_mem (fun i => Fin.elim0 i)))) τY LY (by
      intro i hi
      obtain_dep ⟨a,aj,ia⟩ := fa.2.1 i hi
      obtain_dep ⟨n,nw,ar⟩ := finite a aj
      obtain_dep ⟨β,hβ,bound⟩ := regular n (hL.1.transitive ω wL n nw) a (ht J jY a aj) ar
      refine ⟨β,hβ,(read i β).mpr ⟨a,aj,ia,?_⟩⟩
      intro p hp
      obtain_dep ⟨j,hj,x,_,jp⟩ := ar.1 p hp
      exact ⟨j,(owner.omega.isOrdinal (ZF.modelsKP Z)).transitive n nw j hj,x,bound j x ⟨p,jp,hp⟩,jp⟩)
  obtain_dep ⟨γ,γL,less⟩ := regular τ τL f fY ff
  obtain_dep ⟨D,dY,ds⟩ := sc_range_source_l Z owner.omega ht m owner.theory aY
  have wV := rank.ordinal_subset_l Z ht hV ω wL
  have τV := rank.ordinal_subset_l Z ht hV τ τL
  have gV := rank.ordinal_subset_l Z ht hV γ γL
  have dV := rank.relations_mem_l ht hV hL wV gV dY (by
    intro a ad p hp
    obtain_dep ⟨i,ia⟩ := (ds a).mp ad
    obtain_dep ⟨β,_,iβ⟩ := ff.2.1 i (fa.bound_l ia).1
    obtain_dep ⟨b,_,ib,bt⟩ := (read i β).mp (fs i β iβ)
    have eq := (fn0_function_l (ZF.modelsKP Z) fa).1.2 i b a ib ia
    subst b
    obtain_dep ⟨j,jw,x,xβ,hp⟩ := bt p hp
    exact ⟨j,jw,x,(hL.1.mem γL).transitive β (less i β iβ) x xβ,hp⟩)
  exact rank.relation_mem_l ht hV hL τV dV aY (fun p hp => by
    obtain_dep ⟨i,hi,a,_,ip⟩ := fa.1 p hp
    exact ⟨i,hi,a,(ds a).mpr ⟨i,p,ip,hp⟩,ip⟩)

/-- 在同一个后继目标内，先搬运代表函数列，再用已经进入共同秩段的支撑列逐点求值。 -/
private theorem ec_evaluation_l (CM : M.Models ZFC) {ω τ c X R d N S j J : M.Domain}
    (hw : M.IsOmega ω) (hx : M.TransitiveSet X) (hn : M.TransitiveSet N)
    (mx : Smem_d I c X R) (mn : Smem_d I d N S) (map : Smap_d I ω c d X N j)
    (theory : Sc_theory_d I ω X R)
    (closed : Ec_closed_d τ X) (τN : M.mem τ N) (τj : Rd_entry_d τ τ j)
    (fix : ∀ i, M.mem i τ → Rd_entry_d i i j)
    (uniform : Sc_uniform_d I ω N S τ)
    (cover : ∀ x, M.mem x N → ∃ a D f F, M.mem a J ∧ Rf_fun_d I X R D f ∧
      Rd_entry_d f F j ∧ Rf_val_d I N S a x F)
    (capture : ∀ A, Fn0_d τ J A → M.mem A N) : Ec_closed_d τ N := by
  intro s fs
  let ρ : Env M 7 := ⟨fun i => [s,J,X,R,j,N,S].get i,fun _ => s⟩
  let v : Fin 9 → Term 9 := Term.bound
  let φ : BinarySchema 7 := {
    code := closedₛ[by simp -implicitDefEqProofs [v, Definitional.Formula.FreeClosed]] set[9] ⟪∃ x a D F,
    ⌜rd_entry0_m⌝ₚ(⌜(v 1)⌝ₛ,x,⌜(v 2)⌝ₛ) ∧ a ∈ ⌜(v 3)⌝ₛ ∧
    ⌜(rf_fun_m (𝒞 := kpair_convention_l))⌝ₚ(⌜(v 4)⌝ₛ,⌜(v 5)⌝ₛ,D,⌜(v 0)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(v 0)⌝ₛ,F,⌜(v 6)⌝ₛ) ∧
    ⌜(rf_val_m (𝒞 := kpair_convention_l))⌝ₚ(⌜(v 7)⌝ₛ,⌜(v 8)⌝ₛ,a,x,F)⟫ }
  have read i f : φ.denote ρ i f ↔ ∃ x a D F, Rd_entry_d i x s ∧ M.mem a J ∧
      Rf_fun_d I X R D f ∧ Rd_entry_d f F j ∧ Rf_val_d I N S a x F := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1,rf_fun_sat_l I,rf_val_sat_l I,Definitional.Term.eval_weaken]
    rfl
  -- 两次收集对同一个实际目标和代表函数作选择，定义域是整个 τ。
  obtain_dep ⟨_,G,gG,selected⟩ := ZFC.collect_choice_l I CM φ ρ τ (by
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := fs.2.1 i hi
    obtain_dep ⟨a,D,f,F,ha,ff,fF,val⟩ := cover x hx
    exact ⟨f,(read i f).mpr ⟨x,a,D,F,ix,ha,ff,fF,val⟩⟩)
  have fG := (fn0_of_function_l (ZF.modelsKP Z) gG).retarget_l (fun {i f} h => by
    obtain_dep ⟨_,_,_,_,_,_,fn,_,_⟩ := (read i f).mp (selected i f h)
    exact fn.mem_l I)
  have gX := closed G fG
  obtain_dep ⟨G',gN,gg⟩ := map.1.1.2.2 G gX
  let v₀ : Fin 10 → Term 10 := Term.bound
  let ψ : BinarySchema 8 := {
    code := closedₛ[by simp -implicitDefEqProofs [v₀, Definitional.Formula.FreeClosed]] set[10] ⟪∃ x f D F,
    ⌜rd_entry0_m⌝ₚ(⌜(v₀ 1)⌝ₛ,x,⌜(v₀ 3)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(v₀ 1)⌝ₛ,f,⌜(v₀ 2)⌝ₛ) ∧
    ⌜(rf_fun_m (𝒞 := kpair_convention_l))⌝ₚ(⌜(v₀ 5)⌝ₛ,⌜(v₀ 6)⌝ₛ,D,f) ∧
    ⌜rd_entry0_m⌝ₚ(f,F,⌜(v₀ 7)⌝ₛ) ∧
    ⌜(rf_val_m (𝒞 := kpair_convention_l))⌝ₚ(⌜(v₀ 8)⌝ₛ,⌜(v₀ 9)⌝ₛ,⌜(v₀ 0)⌝ₛ,x,F)⟫ }
  have row i a : ψ.denote (ρ.push G) i a ↔ ∃ x f D F, Rd_entry_d i x s ∧ Rd_entry_d i f G ∧
      Rf_fun_d I X R D f ∧ Rd_entry_d f F j ∧ Rf_val_d I N S a x F := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,rf_fun_sat_l I,rf_val_sat_l I,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨A,fA,rows⟩ := ZFC.uniformize_formula_l I CM ψ (ρ.push G) (X := τ) (Y := J) (by
    intro i hi
    obtain_dep ⟨f,_,hf⟩ := gG.2.2 i hi
    obtain_dep ⟨x,a,D,F,ix,ha,ff,fF,val⟩ := (read i f).mp (selected i f hf)
    exact ⟨a,ha,(row i a).mpr ⟨x,f,D,F,ix,hf,ff,fF,val⟩⟩)
  have aN := capture A (fn0_of_function_l (ZF.modelsKP Z) fA)
  have ey : Rf_ext_d I N S := rf_ext_mem_l I Z.1 hn mn
  have en := ey.native_l I mn.1.2.1
  have value {i x : M.Domain} (ix : Rd_entry_d i x s) :
      ∃ a F D, Rd_entry_d i a A ∧ Rd_entry_d i F G' ∧ Rf_fun_d I N S D F ∧ Rf_val_d I N S a x F := by
    have hi := (fs.bound_l ix).1
    obtain_dep ⟨a,_,ia⟩ := fA.2.2 i hi
    obtain_dep ⟨y,f,D,F,iy,if',ff,fF,val⟩ := (row i a).mp (rows i a ia)
    obtain_dep ⟨D',_,dD⟩ := map.1.1.2.2 D (ff.elim fun h _ => h)
    have eq := (fn0_function_l (ZF.modelsKP Z) fs).1.2 i y x iy ix
    exact_pack ⟨a,F,D',ia,(map.entry_l Z hw hx hn mx mn (fix i hi) fF gg).mp if',
      ff.map_l I Z hw mx.1 mn.1 map dD fF,eq ▸ val⟩
  let L := smdl_structure_l I (R := S) mn.1.2.1
  let t : L.Domain := ⟨τ,τN⟩
  let a₀ : L.Domain := ⟨A,aN⟩
  let g₀ : L.Domain := ⟨G',gN⟩
  let η : Env L 2 := ⟨Fin.cases a₀ (fun _ => g₀),fun _ => t⟩
  let v₁ : Fin 4 → Term 4 := Term.bound
  let χ : BinarySchema 2 := {
    code := closedₛ[by simp -implicitDefEqProofs [v₁, Definitional.Formula.FreeClosed]] set[4] ⟪∃ a f,
    ⌜rd_entry0_m⌝ₚ(⌜(v₁ 1)⌝ₛ,a,⌜(v₁ 2)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(v₁ 1)⌝ₛ,f,⌜(v₁ 3)⌝ₛ) ∧ ⌜rd_entry0_m⌝ₚ(a,⌜(v₁ 0)⌝ₛ,f)⟫ }
  have sat (i x : L.Domain) : χ.denote η i x ↔ ∃ a F : L.Domain,
        Rd_entry_d i a a₀ ∧ Rd_entry_d i F g₀ ∧ Rd_entry_d a x F := by
    simp only [χ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l en,Definitional.Term.eval_weaken]
    rfl
  have entry (i x F : L.Domain) : Rd_entry_d i x F ↔ Rd_entry_d i.val x.val F.val :=
    (rf_val_native_l I mn.1.2.1 en i x F).symm.trans (rf_val_mem_l I Z.1 hn mn F.property)
  obtain_dep ⟨T,B,fn,choose⟩ := uniform.formula_l I Z hw mn.1.2.1 t χ η (by
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := fs.2.1 i.val ((smem_member_l I mn.1 mn.2 i t).mp hi)
    obtain_dep ⟨a,F,_,ia,iF,_,ax⟩ := value ix
    let ac : L.Domain := ⟨a,(rd_entry_transitive_l hn aN ia).2⟩
    let fc : L.Domain := ⟨F,(rd_entry_transitive_l hn gN iF).2⟩
    exact ⟨⟨x,hx⟩,(sat i ⟨x,hx⟩).mpr ⟨ac,fc,
      (entry i ac a₀).mpr ia,(entry i fc g₀).mpr iF,
      (rf_val_native_l I mn.1.2.1 en ac ⟨x,hx⟩ fc).mp ax⟩⟩)
  let ζ : Env L 3 := ⟨Fin.cases T (Fin.cases B (fun _ => t)),fun _ => t⟩
  have ft : Fn0_d τ B.val T.val := by
    have cert := (smem_delta_image_l I mn hn (fn0_delta_l (.bound 2) (.bound 1) (.bound 0)) ζ).mp
      ((fn0_sat_l en ζ (.bound 2) (.bound 1) (.bound 0)).mpr fn)
    have h := (fn0_sat_l Z.1 (image_env_l (Subtype.val : L.Domain → M.Domain) ζ)
      (.bound 2) (.bound 1) (.bound 0)).mp cert
    change Fn0_d τ B.val T.val at h
    exact h
  have uniqueness {i F F' : M.Domain} (u : Rd_entry_d i F G') (v : Rd_entry_d i F' G') :
      F = F' := by
    -- 函数列的内部值域由源内替换给出；初等性保持其函数图。
    obtain_dep ⟨D,hD,ff⟩ := sc_range_source_l Z hw hx mx theory gX
    have fg : Fn0_d τ D G := fG.retarget_l fun {i x} ix => (ff x).mpr ⟨i,ix⟩
    obtain_dep ⟨D',_,dd⟩ := map.1.1.2.2 D hD
    exact (fn0_function_l (ZF.modelsKP Z) ((map.function_l Z hw hx hn mx mn τj dd gg).mp fg)).1.2 i F F' u v
  have eq := ft.ext_l Z.1 fs (fun i hi => by
    obtain_dep ⟨x,_,ix⟩ := fs.2.1 i hi
    obtain_dep ⟨y,_,iy⟩ := ft.2.1 i hi
    obtain_dep ⟨a,F,D,ia,iF,ff,ax⟩ := value ix
    let i' : L.Domain := ⟨i,hn τ τN i hi⟩
    let y' : L.Domain := ⟨y,(rd_entry_transitive_l hn T.property iy).2⟩
    obtain_dep ⟨a',F',ia',iF',v⟩ := (sat i' y').mp (choose i' y' ((entry i' y' T).mpr iy))
    have ea := fA.1.2 i a'.val a ((entry i' a' a₀).mp ia') ia
    have ef := uniqueness ((entry i' F' g₀).mp iF') iF
    have vy := (rf_val_native_l I mn.1.2.1 en a' y' F').mpr v
    have q := ff.unique_l I ey (ea ▸ ef ▸ vy) ax
    exact ⟨x,q ▸ iy,ix⟩)
  exact eq ▸ T.property

/-- 实际跨源短扩展器超幂保持临界点以下的定长闭性。
    函数列只回收到原施加源，支撑列只回收到所属源；传递的是后者的共同低秩图。 -/
theorem It_ultra_d.indexed_closed_l (CM : M.Models ZFC)
    {ω τ κ K X R K' Y R' L F c d N S j : M.Domain}
    (source : Ep_source_d I ω κ K X R) (owner : Ep_source_d I ω κ K' Y R')
    (agree : Ea_agree_d ω κ X Y) (τκ : M.mem τ κ)
    (closed : Ec_closed_d τ X) (owner_closed : Ec_closed_d τ Y)
    (branches : Sc_branch_d ω Y) (hierarchy : Sc_hierarchy_d X) (power : Sc_power_d X)
    (op : Sc_power_d Y) (oc : Sc_cover_d Y)
    (regular : Sc_regular_d Y L) (sizes : Sc_rank_size_d I Y L) (hL : M.IsLimitOrdinal L)
    (loc : It_local_d I ω Y R' κ L F) (strength : Ex_strength_d I ω κ L Y F)
    (hm : Smem_d I c X R) (hn : Smem_d I d N S) (ultra : It_ultra_d I ω κ L F c d j) :
    Ec_closed_d τ N := by
  have hN := ultra.transitive_l Z hn.1
  have u₀ : It_ultra_d I ω κ L F c d j := ultra
  obtain_dep ⟨X₀,R₀,N₀,S₀,J,O,B,D,p,T,V,q,b,C,W,i,e,
    mx,nx,system,limit,model,wc,bij,he,_,constants,hj,comp⟩ := ultra
  obtain_dep ⟨ex,er⟩ := smdl_unique_l I mx.1 hm.1
  obtain_dep ⟨en,es⟩ := smdl_unique_l I nx.1 hn.1
  subst X₀ R₀ N₀ S₀
  obtain_dep ⟨P,hP,subsets⟩ := op K' owner.finite.mem_l
  have reverse : Ea_agree_d ω κ Y X := fun n D A hn hd sub => (agree n D A hn hd sub).symm
  have family := (loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (sf_finite_power_l Z owner.omega owner.transitive owner.code owner.theory
      (owner.finite_l (ZF.modelsKP Z)) hP subsets)).transfer_l reverse
  have coherent := (loc.coherent_l Z (owner.read_source_l Z) owner.code).transfer_l Z reverse
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  have ⟨_,_,hLY,_,pre⟩ := (it_local_mem_l I owner.code).mp loc
  simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
  have κL := pre.1.2.2.2.2.1
  have wL := hL.1.transitive κ κL ω pre.1.2.2.1
  have τL := hL.1.transitive κ κL τ τκ
  have fixed := (ep_seed_collapse_l Z source ord.1.transitive hL.1.transitive family coherent
    (loc.atoms_l Z (owner.read_source_l Z) owner.code)
    ((loc.normal_l Z (owner.read_source_l Z) owner.code).transfer_l Z owner source agree.subset_l)
    system limit wc (fn0_of_function_l (ZF.modelsKP Z) bij.1.1)).2
  have hLN := ep_support_mem_l CM source family coherent system limit model hN hn he fixed ord.1 hL.1
  have hw := hj.omega_l I Z source.omega source.transitive hN hm hn source.omega_mem
  obtain_dep ⟨_,base⟩ := source.successor_l Z hm hn hN hj (hj.1.1.output_mem_of_pairMember hw)
    (fun _ h => h) ((hj.small_l I Z source.omega hm.1 hn.1 hw).mp
      (source.cardinal_small.mono_mem_l I hm source.omega_mem source.below))
  obtain_dep ⟨_,target⟩ := base.rebase_l hLN (hL.1.transitive ω wL)
    (sc_ordinal_small_l Z source.omega hN hn base.theory hLN hL.1)
  have next : Ep_successor_d Z ω κ L X R F N S :=
    ⟨J,O,B,D,p,T,V,q,b,C,W,d,e,system,limit,model,hn,hN,wc,bij,he⟩
  obtain_dep ⟨U,hU,rank,level,_,_,_⟩ := loc.rank_agree_l CM source owner target agree branches op oc
    ((sc_hierarchy_iff_l Z source.omega source.transitive hN hm hn hj).mp hierarchy)
    ((sc_power_iff_l Z source.omega source.transitive hN hm hn hj).mp power) sizes hL next strength
  obtain_dep ⟨k,_,κk⟩ := hj.1.1.2.2 κ source.cardinal_mem
  have crit := u₀.critical_l Z source family owner agree loc κL hm hn κk
  have τj := crit.fixed τ τκ
  have τN := hj.1.1.output_mem_of_pairMember τj
  have uniform := target.collection.uniform_l I
    (sc_ordinal_small_l Z source.omega hN hn target.theory τN (ord.1.mem τκ))
  have hJ := ep_indices_mem_l Z owner hLY system.indices
  refine ec_evaluation_l Z CM (J := J) source.omega source.transitive hN hm hn hj source.theory
    closed τN τj (fun a ha => crit.fixed a (ord.1.transitive τ τκ a ha)) uniform ?_ ?_
  · intro x hx
    obtain_dep ⟨E,hE,Ex⟩ := bij.2 x hx
    obtain_dep ⟨n,a,D,f,nw,aJ,_,space,hf,ff,repr⟩ := ep_repr_surjective_l Z family system limit hE
    obtain_dep ⟨f',hf',image⟩ := hj.1.1.2.2 f hf
    have ax := ep_value_apply_l CM source family coherent system limit model hN hn he fixed constants comp
      image ⟨E,repr,Ex⟩
    exact_pack ⟨a,D,f,f',aJ,(rf_fun_mem_l I Z.1 source.transitive hm (source.space_mem_l Z nw space)).mpr
      (source.function_l Z hf ff),image,(rf_val_mem_l I Z.1 hN hn hf').mpr ax⟩
  · intro A fA
    have hAY := owner_closed A (fA.mono_target_l (owner.transitive J hJ))
    have fin a ha := (system.indices a).mp ha
    exact hN U level.member A
      (ec_indexed_support_l Z owner τL wL hL hLY regular hU rank hJ
        (fun a ha => (fin a ha).elim fun n h => ⟨n,h.1,h.2.1⟩) hAY fA)

/-- 只需各点已经属于源。地面的小集合与它的编号都可以在源外选择。 -/
theorem Ec_closed_d.small_set_l {ω τ c X R A : M.Domain}
    (closed : Ec_closed_d τ X) (hw : M.IsOmega ω) (ωX : M.mem ω X)
    (tr : M.TransitiveSet X) (m : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (size : M.CardinalLessOrEqual I A τ) (sub : M.MemberSubset A X) : M.mem A X := by
  classical
  by_cases nonempty : ∃ a, M.mem a A
  · obtain_dep ⟨a,ha⟩ := nonempty
    obtain_dep ⟨e,inj⟩ := size
    obtain_dep ⟨f,fn,read⟩ := ZF.injection_retract_l I Z inj (fun _ h => h) ha
    have fX := closed f ((fn0_of_function_l (ZF.modelsKP Z) fn).mono_target_l sub)
    obtain_dep ⟨B,bX,bs⟩ := sc_range_source_l Z hw tr m theory fX
    have eq := Z.1.eq_of_same_members B A (fun x => ⟨?_,?_⟩)
    · exact eq ▸ bX
    · intro hx
      obtain_dep ⟨i,ix⟩ := (bs x).mp hx
      exact fn.output_mem_of_pairMember ix
    · intro hx
      obtain_dep ⟨i,_,xi⟩ := inj.1.2.2 x hx
      exact (bs x).mpr ⟨i,read x i xi⟩
  · obtain_dep ⟨o,empty,ow⟩ := hw.1.1
    have eq := Z.1.eq_of_same_members o A
      (fun x => ⟨fun h => (empty x h).elim,fun h => (nonempty ⟨x,h⟩).elim⟩)
    exact eq ▸ tr ω ωX o ow

/-- 实际小函数图可通过原定义域的编号回收，即使原定义域还未作为源内集合给出。 -/
theorem Ec_closed_d.small_graph_l (CM : M.Models ZFC) {ω τ c X R A B F : M.Domain}
    (closed : Ec_closed_d τ X) (hw : M.IsOmega ω) (ωX : M.mem ω X)
    (tr : M.TransitiveSet X) (m : Smem_d I c X R) (theory : Sc_theory_d I ω X R)
    (pair : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
    (size : M.CardinalLessOrEqual I A τ) (f : Fn0_d A B F) (keys : M.MemberSubset A X)
    (values : ∀ a b, Rd_entry_d a b F → M.mem b X) : M.mem F X := by
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.existsMem (.bound 2) (kpair0_m (.bound 1) (.bound 2) .newest) }
  have sat a p : φ.denote ρ a p ↔ ∃ b, M.mem b B ∧ KPair_d M p a b := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,fg,read⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := A) (Y := F) (by
    intro a ha
    obtain_dep ⟨b,hb,p,hp,pF⟩ := f.2.1 a ha
    exact ⟨p,pF,(sat a p).mpr ⟨b,hb,hp⟩⟩)
  have onto p (hp : M.mem p F) : ∃ a, M.mem a A ∧ M.PairMember I a p g := by
    obtain_dep ⟨a,ha,b,hb,pab⟩ := f.1 p hp
    obtain_dep ⟨q,qF,aq⟩ := fg.2.2 a ha
    obtain_dep ⟨c,_,qac⟩ := (sat a q).mp (read a q aq)
    have cb := (fn0_function_l (ZF.modelsKP Z) f).1.2 a c b ⟨q,qac,qF⟩ ⟨p,pab,hp⟩
    subst c
    have eq := kpair_unique_l M Z.1 qac pab
    exact ⟨a,ha,eq ▸ aq⟩
  obtain_dep ⟨h,hi⟩ := ZFC.surjection_bound_l I CM fg onto
  obtain_dep ⟨e,ei⟩ := size
  refine closed.small_set_l Z hw ωX tr m theory (ZF.exists_compositionInjection Z I hi ei) ?_
  intro p hp
  obtain_dep ⟨a,ha,b,_,pab⟩ := f.1 p hp
  have aX := keys a ha
  have bX := values a b ⟨p,pab,hp⟩
  obtain_dep ⟨s,hs,sa⟩ := pair a a aX aX
  obtain_dep ⟨t,ht,tab⟩ := pair a b aX bX
  obtain_dep ⟨p',hp',pst⟩ := pair s t hs ht
  have p'pair : KPair_d M p' a b := ⟨s,t,fun x => (sa x).trans ⟨fun h => h.elim id id,Or.inl⟩,tab,pst⟩
  have eq := kpair_unique_l M Z.1 p'pair pab
  exact eq ▸ hp'

end YesMetaZFC.SetTheory.LargeCardinal
