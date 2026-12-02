// Lean compiler output
// Module: HerbrandCollection.GapBatch
// Imports: public import Init public meta import Init public import HerbrandCollection.LastConflict
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__range(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0(uint8_t);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0___boxed(lean_object*);
static const lean_closure_object lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__0 = (const lean_object*)&lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__0_value;
static const lean_ctor_object lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__0_value)}};
static const lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__1 = (const lean_object*)&lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__1_value;
static lean_once_cell_t lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2;
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega;
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorIdx(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_first_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_first_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_past_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_past_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_higher_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_higher_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_spare_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_spare_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_lookup_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_lookup_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorIdx(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_member_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_member_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_inNext_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_inNext_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_full_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_full_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_maximal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_maximal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_noMax_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_noMax_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorIdx(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ret_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ret_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ask_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ask_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_call_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_call_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__val(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__code(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00HerbrandGapBatch_gb__queries_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__2(lean_object*, lean_object*);
static const lean_array_object lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries___closed__0 = (const lean_object*)&lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries___closed__0_value;
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries(lean_object*);
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0(lean_object* v___x_1_, lean_object* v_f_2_, lean_object* v_x_3_){
_start:
{
if (lean_obj_tag(v_x_3_) == 0)
{
lean_dec_ref(v_f_2_);
lean_inc_ref(v___x_1_);
return v___x_1_;
}
else
{
lean_object* v_val_4_; lean_object* v___x_5_; 
v_val_4_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_val_4_);
lean_dec_ref_known(v_x_3_, 1);
v___x_5_ = lean_apply_1(v_f_2_, v_val_4_);
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0___boxed(lean_object* v___x_6_, lean_object* v_f_7_, lean_object* v_x_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0(v___x_6_, v_f_7_, v_x_8_);
lean_dec_ref(v___x_6_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ(lean_object* v_x_10_){
_start:
{
lean_object* v_f_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_20_; 
v_f_11_ = lean_ctor_get(v_x_10_, 0);
v_isSharedCheck_20_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_20_ == 0)
{
v___x_13_ = v_x_10_;
v_isShared_14_ = v_isSharedCheck_20_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_f_11_);
lean_dec(v_x_10_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_20_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___x_16_; 
lean_inc_ref(v_f_11_);
if (v_isShared_14_ == 0)
{
v___x_16_ = v___x_13_;
goto v_reusejp_15_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_f_11_);
v___x_16_ = v_reuseFailAlloc_19_;
goto v_reusejp_15_;
}
v_reusejp_15_:
{
lean_object* v___f_17_; lean_object* v___x_18_; 
v___f_17_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ___lam__0___boxed), 3, 2);
lean_closure_set(v___f_17_, 0, v___x_16_);
lean_closure_set(v___f_17_, 1, v_f_11_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___f_17_);
return v___x_18_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter(lean_object* v_p_21_, lean_object* v_x_22_){
_start:
{
lean_object* v_zero_23_; uint8_t v_isZero_24_; 
v_zero_23_ = lean_unsigned_to_nat(0u);
v_isZero_24_ = lean_nat_dec_eq(v_x_22_, v_zero_23_);
if (v_isZero_24_ == 1)
{
lean_inc_ref(v_p_21_);
return v_p_21_;
}
else
{
lean_object* v_one_25_; lean_object* v_n_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v_one_25_ = lean_unsigned_to_nat(1u);
v_n_26_ = lean_nat_sub(v_x_22_, v_one_25_);
v___x_27_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter(v_p_21_, v_n_26_);
lean_dec(v_n_26_);
v___x_28_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__succ(v___x_27_);
return v___x_28_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter___boxed(lean_object* v_p_29_, lean_object* v_x_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter(v_p_29_, v_x_30_);
lean_dec(v_x_30_);
lean_dec_ref(v_p_29_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__range(lean_object* v_p_32_){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lean_alloc_closure((void*)(lp_herbrandCollectionNotes_HerbrandGapBatch_gb__iter___boxed), 2, 1);
lean_closure_set(v___x_33_, 0, v_p_32_);
v___x_34_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0(uint8_t v_t_35_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0___boxed(lean_object* v_t_36_){
_start:
{
uint8_t v_t_boxed_37_; lean_object* v_res_38_; 
v_t_boxed_37_ = lean_unbox(v_t_36_);
v_res_38_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___lam__0(v_t_boxed_37_);
return v_res_38_;
}
}
static lean_object* _init_lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = ((lean_object*)(lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__1));
v___x_43_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__range(v___x_42_);
return v___x_43_;
}
}
static lean_object* _init_lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega(void){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = lean_obj_once(&lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2, &lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2_once, _init_lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega___closed__2);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorIdx(lean_object* v_x_45_){
_start:
{
switch(lean_obj_tag(v_x_45_))
{
case 0:
{
lean_object* v___x_46_; 
v___x_46_ = lean_unsigned_to_nat(0u);
return v___x_46_;
}
case 1:
{
lean_object* v___x_47_; 
v___x_47_ = lean_unsigned_to_nat(1u);
return v___x_47_;
}
case 2:
{
lean_object* v___x_48_; 
v___x_48_ = lean_unsigned_to_nat(2u);
return v___x_48_;
}
case 3:
{
lean_object* v___x_49_; 
v___x_49_ = lean_unsigned_to_nat(3u);
return v___x_49_;
}
default: 
{
lean_object* v___x_50_; 
v___x_50_ = lean_unsigned_to_nat(4u);
return v___x_50_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorIdx___boxed(lean_object* v_x_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorIdx(v_x_51_);
lean_dec(v_x_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(lean_object* v_t_53_, lean_object* v_k_54_){
_start:
{
if (lean_obj_tag(v_t_53_) == 4)
{
lean_object* v_level_55_; lean_object* v___x_56_; 
v_level_55_ = lean_ctor_get(v_t_53_, 0);
lean_inc(v_level_55_);
lean_dec_ref_known(v_t_53_, 1);
v___x_56_ = lean_apply_1(v_k_54_, v_level_55_);
return v___x_56_;
}
else
{
lean_dec(v_t_53_);
return v_k_54_;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim(lean_object* v_motive_57_, lean_object* v_ctorIdx_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_k_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_59_, v_k_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___boxed(lean_object* v_motive_63_, lean_object* v_ctorIdx_64_, lean_object* v_t_65_, lean_object* v_h_66_, lean_object* v_k_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim(v_motive_63_, v_ctorIdx_64_, v_t_65_, v_h_66_, v_k_67_);
lean_dec(v_ctorIdx_64_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_first_elim___redArg(lean_object* v_t_69_, lean_object* v_first_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_69_, v_first_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_first_elim(lean_object* v_motive_72_, lean_object* v_t_73_, lean_object* v_h_74_, lean_object* v_first_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_73_, v_first_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_past_elim___redArg(lean_object* v_t_77_, lean_object* v_past_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_77_, v_past_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_past_elim(lean_object* v_motive_80_, lean_object* v_t_81_, lean_object* v_h_82_, lean_object* v_past_83_){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_81_, v_past_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_higher_elim___redArg(lean_object* v_t_85_, lean_object* v_higher_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_85_, v_higher_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_higher_elim(lean_object* v_motive_88_, lean_object* v_t_89_, lean_object* v_h_90_, lean_object* v_higher_91_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_89_, v_higher_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_spare_elim___redArg(lean_object* v_t_93_, lean_object* v_spare_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_93_, v_spare_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_spare_elim(lean_object* v_motive_96_, lean_object* v_t_97_, lean_object* v_h_98_, lean_object* v_spare_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_97_, v_spare_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_lookup_elim___redArg(lean_object* v_t_101_, lean_object* v_lookup_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_101_, v_lookup_102_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_lookup_elim(lean_object* v_motive_104_, lean_object* v_t_105_, lean_object* v_h_106_, lean_object* v_lookup_107_){
_start:
{
lean_object* v___x_108_; 
v___x_108_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__fn_ctorElim___redArg(v_t_105_, v_lookup_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorIdx(lean_object* v_x_109_){
_start:
{
switch(lean_obj_tag(v_x_109_))
{
case 0:
{
lean_object* v___x_110_; 
v___x_110_ = lean_unsigned_to_nat(0u);
return v___x_110_;
}
case 1:
{
lean_object* v___x_111_; 
v___x_111_ = lean_unsigned_to_nat(1u);
return v___x_111_;
}
case 2:
{
lean_object* v___x_112_; 
v___x_112_ = lean_unsigned_to_nat(2u);
return v___x_112_;
}
case 3:
{
lean_object* v___x_113_; 
v___x_113_ = lean_unsigned_to_nat(3u);
return v___x_113_;
}
default: 
{
lean_object* v___x_114_; 
v___x_114_ = lean_unsigned_to_nat(4u);
return v___x_114_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorIdx___boxed(lean_object* v_x_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorIdx(v_x_115_);
lean_dec(v_x_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(lean_object* v_t_117_, lean_object* v_k_118_){
_start:
{
switch(lean_obj_tag(v_t_117_))
{
case 0:
{
lean_object* v_level_119_; lean_object* v___x_120_; 
v_level_119_ = lean_ctor_get(v_t_117_, 0);
lean_inc(v_level_119_);
lean_dec_ref_known(v_t_117_, 1);
v___x_120_ = lean_apply_1(v_k_118_, v_level_119_);
return v___x_120_;
}
case 1:
{
lean_object* v_level_121_; lean_object* v___x_122_; 
v_level_121_ = lean_ctor_get(v_t_117_, 0);
lean_inc(v_level_121_);
lean_dec_ref_known(v_t_117_, 1);
v___x_122_ = lean_apply_1(v_k_118_, v_level_121_);
return v___x_122_;
}
default: 
{
lean_dec(v_t_117_);
return v_k_118_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim(lean_object* v_motive_123_, lean_object* v_ctorIdx_124_, lean_object* v_t_125_, lean_object* v_h_126_, lean_object* v_k_127_){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_125_, v_k_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___boxed(lean_object* v_motive_129_, lean_object* v_ctorIdx_130_, lean_object* v_t_131_, lean_object* v_h_132_, lean_object* v_k_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim(v_motive_129_, v_ctorIdx_130_, v_t_131_, v_h_132_, v_k_133_);
lean_dec(v_ctorIdx_130_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_member_elim___redArg(lean_object* v_t_135_, lean_object* v_member_136_){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_135_, v_member_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_member_elim(lean_object* v_motive_138_, lean_object* v_t_139_, lean_object* v_h_140_, lean_object* v_member_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_139_, v_member_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_inNext_elim___redArg(lean_object* v_t_143_, lean_object* v_inNext_144_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_143_, v_inNext_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_inNext_elim(lean_object* v_motive_146_, lean_object* v_t_147_, lean_object* v_h_148_, lean_object* v_inNext_149_){
_start:
{
lean_object* v___x_150_; 
v___x_150_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_147_, v_inNext_149_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_full_elim___redArg(lean_object* v_t_151_, lean_object* v_full_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_151_, v_full_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_full_elim(lean_object* v_motive_154_, lean_object* v_t_155_, lean_object* v_h_156_, lean_object* v_full_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_155_, v_full_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_maximal_elim___redArg(lean_object* v_t_159_, lean_object* v_maximal_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_159_, v_maximal_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_maximal_elim(lean_object* v_motive_162_, lean_object* v_t_163_, lean_object* v_h_164_, lean_object* v_maximal_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_163_, v_maximal_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_noMax_elim___redArg(lean_object* v_t_167_, lean_object* v_noMax_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_167_, v_noMax_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_noMax_elim(lean_object* v_motive_170_, lean_object* v_t_171_, lean_object* v_h_172_, lean_object* v_noMax_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag_ctorElim___redArg(v_t_171_, v_noMax_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(lean_object* v_x_175_, lean_object* v_x_176_){
_start:
{
switch(lean_obj_tag(v_x_175_))
{
case 0:
{
lean_inc(v_x_176_);
return v_x_176_;
}
case 3:
{
lean_object* v___x_177_; 
v___x_177_ = lean_unsigned_to_nat(0u);
return v___x_177_;
}
case 4:
{
lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_178_ = lean_unsigned_to_nat(1u);
v___x_179_ = lean_nat_add(v_x_176_, v___x_178_);
return v___x_179_;
}
default: 
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(1u);
v___x_181_ = lean_nat_add(v_x_176_, v___x_180_);
return v___x_181_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read___boxed(lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(v_x_182_, v_x_183_);
lean_dec(v_x_183_);
lean_dec(v_x_182_);
return v_res_184_;
}
}
LEAN_EXPORT uint8_t lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val(lean_object* v_p_185_, lean_object* v_x_186_, lean_object* v_x_187_){
_start:
{
switch(lean_obj_tag(v_x_186_))
{
case 0:
{
lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_196_; 
v_isSharedCheck_196_ = !lean_is_exclusive(v_x_186_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; 
v_unused_197_ = lean_ctor_get(v_x_186_, 0);
lean_dec(v_unused_197_);
v___x_189_ = v_x_186_;
v_isShared_190_ = v_isSharedCheck_196_;
goto v_resetjp_188_;
}
else
{
lean_dec(v_x_186_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_196_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_192_; 
if (v_isShared_190_ == 0)
{
lean_ctor_set_tag(v___x_189_, 1);
lean_ctor_set(v___x_189_, 0, v_x_187_);
v___x_192_ = v___x_189_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_x_187_);
v___x_192_ = v_reuseFailAlloc_195_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_193_ = lean_apply_1(v_p_185_, v___x_192_);
v___x_194_ = lean_unbox(v___x_193_);
return v___x_194_;
}
}
}
case 2:
{
uint8_t v___x_198_; 
lean_dec(v_x_187_);
lean_dec_ref(v_p_185_);
v___x_198_ = 1;
return v___x_198_;
}
case 4:
{
uint8_t v___x_199_; 
lean_dec(v_x_187_);
lean_dec_ref(v_p_185_);
v___x_199_ = 1;
return v___x_199_;
}
default: 
{
uint8_t v___x_200_; 
lean_dec(v_x_187_);
lean_dec(v_x_186_);
lean_dec_ref(v_p_185_);
v___x_200_ = 0;
return v___x_200_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val___boxed(lean_object* v_p_201_, lean_object* v_x_202_, lean_object* v_x_203_){
_start:
{
uint8_t v_res_204_; lean_object* v_r_205_; 
v_res_204_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val(v_p_201_, v_x_202_, v_x_203_);
v_r_205_ = lean_box(v_res_204_);
return v_r_205_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorIdx(lean_object* v_x_206_){
_start:
{
switch(lean_obj_tag(v_x_206_))
{
case 0:
{
lean_object* v___x_207_; 
v___x_207_ = lean_unsigned_to_nat(0u);
return v___x_207_;
}
case 1:
{
lean_object* v___x_208_; 
v___x_208_ = lean_unsigned_to_nat(1u);
return v___x_208_;
}
default: 
{
lean_object* v___x_209_; 
v___x_209_ = lean_unsigned_to_nat(2u);
return v___x_209_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorIdx___boxed(lean_object* v_x_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorIdx(v_x_210_);
lean_dec_ref(v_x_210_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(lean_object* v_t_212_, lean_object* v_k_213_){
_start:
{
switch(lean_obj_tag(v_t_212_))
{
case 0:
{
lean_object* v_n_214_; lean_object* v___x_215_; 
v_n_214_ = lean_ctor_get(v_t_212_, 0);
lean_inc(v_n_214_);
lean_dec_ref_known(v_t_212_, 1);
v___x_215_ = lean_apply_1(v_k_213_, v_n_214_);
return v___x_215_;
}
case 1:
{
lean_object* v_flag_216_; lean_object* v_i_217_; lean_object* v_yes_218_; lean_object* v_no_219_; lean_object* v___x_220_; 
v_flag_216_ = lean_ctor_get(v_t_212_, 0);
lean_inc(v_flag_216_);
v_i_217_ = lean_ctor_get(v_t_212_, 1);
lean_inc(v_i_217_);
v_yes_218_ = lean_ctor_get(v_t_212_, 2);
lean_inc_ref(v_yes_218_);
v_no_219_ = lean_ctor_get(v_t_212_, 3);
lean_inc_ref(v_no_219_);
lean_dec_ref_known(v_t_212_, 4);
v___x_220_ = lean_apply_4(v_k_213_, v_flag_216_, v_i_217_, v_yes_218_, v_no_219_);
return v___x_220_;
}
default: 
{
lean_object* v_fn_221_; lean_object* v_i_222_; lean_object* v_next_223_; lean_object* v___x_224_; 
v_fn_221_ = lean_ctor_get(v_t_212_, 0);
lean_inc(v_fn_221_);
v_i_222_ = lean_ctor_get(v_t_212_, 1);
lean_inc(v_i_222_);
v_next_223_ = lean_ctor_get(v_t_212_, 2);
lean_inc_ref(v_next_223_);
lean_dec_ref_known(v_t_212_, 3);
v___x_224_ = lean_apply_3(v_k_213_, v_fn_221_, v_i_222_, v_next_223_);
return v___x_224_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim(lean_object* v_motive_225_, lean_object* v_ctorIdx_226_, lean_object* v_t_227_, lean_object* v_h_228_, lean_object* v_k_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_227_, v_k_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___boxed(lean_object* v_motive_231_, lean_object* v_ctorIdx_232_, lean_object* v_t_233_, lean_object* v_h_234_, lean_object* v_k_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim(v_motive_231_, v_ctorIdx_232_, v_t_233_, v_h_234_, v_k_235_);
lean_dec(v_ctorIdx_232_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ret_elim___redArg(lean_object* v_t_237_, lean_object* v_ret_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_237_, v_ret_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ret_elim(lean_object* v_motive_240_, lean_object* v_t_241_, lean_object* v_h_242_, lean_object* v_ret_243_){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_241_, v_ret_243_);
return v___x_244_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ask_elim___redArg(lean_object* v_t_245_, lean_object* v_ask_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_245_, v_ask_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ask_elim(lean_object* v_motive_248_, lean_object* v_t_249_, lean_object* v_h_250_, lean_object* v_ask_251_){
_start:
{
lean_object* v___x_252_; 
v___x_252_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_249_, v_ask_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_call_elim___redArg(lean_object* v_t_253_, lean_object* v_call_254_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_253_, v_call_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_call_elim(lean_object* v_motive_256_, lean_object* v_t_257_, lean_object* v_h_258_, lean_object* v_call_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__prog_ctorElim___redArg(v_t_257_, v_call_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__val(lean_object* v_p_261_, lean_object* v_x_262_){
_start:
{
switch(lean_obj_tag(v_x_262_))
{
case 0:
{
lean_object* v_n_263_; 
lean_dec_ref(v_p_261_);
v_n_263_ = lean_ctor_get(v_x_262_, 0);
lean_inc(v_n_263_);
lean_dec_ref_known(v_x_262_, 1);
return v_n_263_;
}
case 1:
{
lean_object* v_flag_264_; lean_object* v_i_265_; lean_object* v_yes_266_; lean_object* v_no_267_; uint8_t v___x_268_; 
v_flag_264_ = lean_ctor_get(v_x_262_, 0);
lean_inc(v_flag_264_);
v_i_265_ = lean_ctor_get(v_x_262_, 1);
lean_inc(v_i_265_);
v_yes_266_ = lean_ctor_get(v_x_262_, 2);
lean_inc_ref(v_yes_266_);
v_no_267_ = lean_ctor_get(v_x_262_, 3);
lean_inc_ref(v_no_267_);
lean_dec_ref_known(v_x_262_, 4);
lean_inc_ref(v_p_261_);
v___x_268_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__flag__val(v_p_261_, v_flag_264_, v_i_265_);
if (v___x_268_ == 0)
{
lean_dec_ref(v_yes_266_);
v_x_262_ = v_no_267_;
goto _start;
}
else
{
lean_dec_ref(v_no_267_);
v_x_262_ = v_yes_266_;
goto _start;
}
}
default: 
{
lean_object* v_fn_271_; lean_object* v_i_272_; lean_object* v_next_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v_fn_271_ = lean_ctor_get(v_x_262_, 0);
lean_inc(v_fn_271_);
v_i_272_ = lean_ctor_get(v_x_262_, 1);
lean_inc(v_i_272_);
v_next_273_ = lean_ctor_get(v_x_262_, 2);
lean_inc_ref(v_next_273_);
lean_dec_ref_known(v_x_262_, 3);
v___x_274_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(v_fn_271_, v_i_272_);
lean_dec(v_i_272_);
lean_dec(v_fn_271_);
v___x_275_ = lean_apply_1(v_next_273_, v___x_274_);
v_x_262_ = v___x_275_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(lean_object* v_x_277_){
_start:
{
switch(lean_obj_tag(v_x_277_))
{
case 0:
{
lean_object* v_n_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v_n_278_ = lean_ctor_get(v_x_277_, 0);
lean_inc(v_n_278_);
lean_dec_ref_known(v_x_277_, 1);
v___x_279_ = lean_box(0);
v___x_280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_280_, 0, v_n_278_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
return v___x_280_;
}
case 1:
{
lean_object* v_i_281_; lean_object* v_yes_282_; lean_object* v_no_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v_i_281_ = lean_ctor_get(v_x_277_, 1);
lean_inc(v_i_281_);
v_yes_282_ = lean_ctor_get(v_x_277_, 2);
lean_inc_ref(v_yes_282_);
v_no_283_ = lean_ctor_get(v_x_277_, 3);
lean_inc_ref(v_no_283_);
lean_dec_ref_known(v_x_277_, 4);
v___x_284_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(v_yes_282_);
v___x_285_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(v_no_283_);
v___x_286_ = l_List_appendTR___redArg(v___x_284_, v___x_285_);
v___x_287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_287_, 0, v_i_281_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
return v___x_287_;
}
default: 
{
lean_object* v_fn_288_; lean_object* v_i_289_; lean_object* v_next_290_; lean_object* v_j_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v_fn_288_ = lean_ctor_get(v_x_277_, 0);
lean_inc(v_fn_288_);
v_i_289_ = lean_ctor_get(v_x_277_, 1);
lean_inc(v_i_289_);
v_next_290_ = lean_ctor_get(v_x_277_, 2);
lean_inc_ref(v_next_290_);
lean_dec_ref_known(v_x_277_, 3);
v_j_291_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(v_fn_288_, v_i_289_);
lean_dec(v_fn_288_);
lean_inc(v_j_291_);
v___x_292_ = lean_apply_1(v_next_290_, v_j_291_);
v___x_293_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(v___x_292_);
v___x_294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_294_, 0, v_j_291_);
lean_ctor_set(v___x_294_, 1, v___x_293_);
v___x_295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_295_, 0, v_i_289_);
lean_ctor_set(v___x_295_, 1, v___x_294_);
return v___x_295_;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__code(lean_object* v_x_296_){
_start:
{
switch(lean_obj_tag(v_x_296_))
{
case 0:
{
lean_object* v_n_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_305_; 
v_n_297_ = lean_ctor_get(v_x_296_, 0);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_296_);
if (v_isSharedCheck_305_ == 0)
{
v___x_299_ = v_x_296_;
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_n_297_);
lean_dec(v_x_296_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_302_; 
if (v_isShared_300_ == 0)
{
lean_ctor_set_tag(v___x_299_, 1);
v___x_302_ = v___x_299_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_n_297_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
return v___x_303_;
}
}
}
case 1:
{
lean_object* v_flag_306_; 
v_flag_306_ = lean_ctor_get(v_x_296_, 0);
lean_inc(v_flag_306_);
switch(lean_obj_tag(v_flag_306_))
{
case 0:
{
lean_object* v_i_307_; lean_object* v_yes_308_; lean_object* v_no_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_319_; 
v_i_307_ = lean_ctor_get(v_x_296_, 1);
lean_inc(v_i_307_);
v_yes_308_ = lean_ctor_get(v_x_296_, 2);
lean_inc_ref(v_yes_308_);
v_no_309_ = lean_ctor_get(v_x_296_, 3);
lean_inc_ref(v_no_309_);
lean_dec_ref_known(v_x_296_, 4);
v_isSharedCheck_319_ = !lean_is_exclusive(v_flag_306_);
if (v_isSharedCheck_319_ == 0)
{
lean_object* v_unused_320_; 
v_unused_320_ = lean_ctor_get(v_flag_306_, 0);
lean_dec(v_unused_320_);
v___x_311_ = v_flag_306_;
v_isShared_312_ = v_isSharedCheck_319_;
goto v_resetjp_310_;
}
else
{
lean_dec(v_flag_306_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_319_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_314_; 
if (v_isShared_312_ == 0)
{
lean_ctor_set_tag(v___x_311_, 1);
lean_ctor_set(v___x_311_, 0, v_i_307_);
v___x_314_ = v___x_311_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_i_307_);
v___x_314_ = v_reuseFailAlloc_318_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_315_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__code(v_yes_308_);
v___x_316_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__code(v_no_309_);
v___x_317_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_317_, 0, v___x_314_);
lean_ctor_set(v___x_317_, 1, v___x_315_);
lean_ctor_set(v___x_317_, 2, v___x_316_);
return v___x_317_;
}
}
}
case 2:
{
lean_object* v_yes_321_; 
v_yes_321_ = lean_ctor_get(v_x_296_, 2);
lean_inc_ref(v_yes_321_);
lean_dec_ref_known(v_x_296_, 4);
v_x_296_ = v_yes_321_;
goto _start;
}
case 4:
{
lean_object* v_yes_323_; 
v_yes_323_ = lean_ctor_get(v_x_296_, 2);
lean_inc_ref(v_yes_323_);
lean_dec_ref_known(v_x_296_, 4);
v_x_296_ = v_yes_323_;
goto _start;
}
default: 
{
lean_object* v_no_325_; 
lean_dec(v_flag_306_);
v_no_325_ = lean_ctor_get(v_x_296_, 3);
lean_inc_ref(v_no_325_);
lean_dec_ref_known(v_x_296_, 4);
v_x_296_ = v_no_325_;
goto _start;
}
}
}
default: 
{
lean_object* v_fn_327_; lean_object* v_i_328_; lean_object* v_next_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v_fn_327_ = lean_ctor_get(v_x_296_, 0);
lean_inc(v_fn_327_);
v_i_328_ = lean_ctor_get(v_x_296_, 1);
lean_inc(v_i_328_);
v_next_329_ = lean_ctor_get(v_x_296_, 2);
lean_inc_ref(v_next_329_);
lean_dec_ref_known(v_x_296_, 3);
v___x_330_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__read(v_fn_327_, v_i_328_);
lean_dec(v_i_328_);
lean_dec(v_fn_327_);
v___x_331_ = lean_apply_1(v_next_329_, v___x_330_);
v_x_296_ = v___x_331_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__0(lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
if (lean_obj_tag(v_a_333_) == 0)
{
lean_object* v___x_335_; 
v___x_335_ = l_List_reverse___redArg(v_a_334_);
return v___x_335_;
}
else
{
lean_object* v_head_336_; lean_object* v_tail_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_346_; 
v_head_336_ = lean_ctor_get(v_a_333_, 0);
v_tail_337_ = lean_ctor_get(v_a_333_, 1);
v_isSharedCheck_346_ = !lean_is_exclusive(v_a_333_);
if (v_isSharedCheck_346_ == 0)
{
v___x_339_ = v_a_333_;
v_isShared_340_ = v_isSharedCheck_346_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_tail_337_);
lean_inc(v_head_336_);
lean_dec(v_a_333_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_346_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_341_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__code(v_head_336_);
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 1, v_a_334_);
lean_ctor_set(v___x_339_, 0, v___x_341_);
v___x_343_ = v___x_339_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_341_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_a_334_);
v___x_343_ = v_reuseFailAlloc_345_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
v_a_333_ = v_tail_337_;
v_a_334_ = v___x_343_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00HerbrandGapBatch_gb__queries_spec__1(lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
if (lean_obj_tag(v_a_347_) == 0)
{
lean_object* v___x_349_; 
v___x_349_ = lean_array_to_list(v_a_348_);
return v___x_349_;
}
else
{
lean_object* v_head_350_; lean_object* v_tail_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v_head_350_ = lean_ctor_get(v_a_347_, 0);
lean_inc(v_head_350_);
v_tail_351_ = lean_ctor_get(v_a_347_, 1);
lean_inc(v_tail_351_);
lean_dec_ref_known(v_a_347_, 2);
v___x_352_ = lp_herbrandCollectionNotes_HerbrandGapBatch_gb__uses(v_head_350_);
v___x_353_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_348_, v___x_352_);
v_a_347_ = v_tail_351_;
v_a_348_ = v___x_353_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__2(lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
if (lean_obj_tag(v_a_355_) == 0)
{
lean_object* v___x_357_; 
v___x_357_ = l_List_reverse___redArg(v_a_356_);
return v___x_357_;
}
else
{
lean_object* v_head_358_; lean_object* v_tail_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_369_; 
v_head_358_ = lean_ctor_get(v_a_355_, 0);
v_tail_359_ = lean_ctor_get(v_a_355_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_a_355_);
if (v_isSharedCheck_369_ == 0)
{
v___x_361_ = v_a_355_;
v_isShared_362_ = v_isSharedCheck_369_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_tail_359_);
lean_inc(v_head_358_);
lean_dec(v_a_355_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_369_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_363_, 0, v_head_358_);
v___x_364_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_364_, 0, v___x_363_);
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 1, v_a_356_);
lean_ctor_set(v___x_361_, 0, v___x_364_);
v___x_366_ = v___x_361_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_364_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_a_356_);
v___x_366_ = v_reuseFailAlloc_368_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
v_a_355_ = v_tail_359_;
v_a_356_ = v___x_366_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries(lean_object* v_es_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_373_ = lean_box(0);
lean_inc(v_es_372_);
v___x_374_ = lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__0(v_es_372_, v___x_373_);
v___x_375_ = ((lean_object*)(lp_herbrandCollectionNotes_HerbrandGapBatch_gb__queries___closed__0));
v___x_376_ = lp_herbrandCollectionNotes___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00HerbrandGapBatch_gb__queries_spec__1(v_es_372_, v___x_375_);
v___x_377_ = lp_herbrandCollectionNotes_List_mapTR_loop___at___00HerbrandGapBatch_gb__queries_spec__2(v___x_376_, v___x_373_);
v___x_378_ = l_List_appendTR___redArg(v___x_374_, v___x_377_);
return v___x_378_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_herbrandCollectionNotes_HerbrandCollection_LastConflict(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_herbrandCollectionNotes_HerbrandCollection_GapBatch(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_herbrandCollectionNotes_HerbrandCollection_LastConflict(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega = _init_lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega();
lean_mark_persistent(lp_herbrandCollectionNotes_HerbrandGapBatch_gb__omega);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
