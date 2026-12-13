// Lean compiler output
// Module: DischargeCalculus
// Imports: public import Init public meta import Init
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_sorting_x2dnetworks_applyComp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_sorting_x2dnetworks_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_sorting_x2dnetworks_applyComp(lean_object* v_c_1_, lean_object* v_v_2_, lean_object* v_a_3_){
_start:
{
lean_object* v_fst_4_; lean_object* v_snd_5_; uint8_t v___x_6_; 
v_fst_4_ = lean_ctor_get(v_c_1_, 0);
lean_inc(v_fst_4_);
v_snd_5_ = lean_ctor_get(v_c_1_, 1);
lean_inc(v_snd_5_);
lean_dec_ref(v_c_1_);
v___x_6_ = lean_nat_dec_eq(v_a_3_, v_fst_4_);
if (v___x_6_ == 0)
{
uint8_t v___x_7_; 
v___x_7_ = lean_nat_dec_eq(v_a_3_, v_snd_5_);
if (v___x_7_ == 0)
{
lean_object* v___x_8_; 
lean_dec(v_snd_5_);
lean_dec(v_fst_4_);
v___x_8_ = lean_apply_1(v_v_2_, v_a_3_);
return v___x_8_;
}
else
{
lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
lean_dec(v_a_3_);
lean_inc_ref(v_v_2_);
v___x_9_ = lean_apply_1(v_v_2_, v_fst_4_);
v___x_10_ = lean_apply_1(v_v_2_, v_snd_5_);
v___x_11_ = lean_nat_dec_le(v___x_9_, v___x_10_);
if (v___x_11_ == 0)
{
lean_dec(v___x_10_);
return v___x_9_;
}
else
{
lean_dec(v___x_9_);
return v___x_10_;
}
}
}
else
{
lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; 
lean_dec(v_a_3_);
lean_inc_ref(v_v_2_);
v___x_12_ = lean_apply_1(v_v_2_, v_fst_4_);
v___x_13_ = lean_apply_1(v_v_2_, v_snd_5_);
v___x_14_ = lean_nat_dec_le(v___x_12_, v___x_13_);
if (v___x_14_ == 0)
{
lean_dec(v___x_12_);
return v___x_13_;
}
else
{
lean_dec(v___x_13_);
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* lp_sorting_x2dnetworks_run(lean_object* v_x_15_, lean_object* v_x_16_, lean_object* v_a_17_){
_start:
{
if (lean_obj_tag(v_x_15_) == 0)
{
lean_object* v___x_18_; 
v___x_18_ = lean_apply_1(v_x_16_, v_a_17_);
return v___x_18_;
}
else
{
lean_object* v_head_19_; lean_object* v_tail_20_; lean_object* v___x_21_; 
v_head_19_ = lean_ctor_get(v_x_15_, 0);
lean_inc(v_head_19_);
v_tail_20_ = lean_ctor_get(v_x_15_, 1);
lean_inc(v_tail_20_);
lean_dec_ref_known(v_x_15_, 2);
v___x_21_ = lean_alloc_closure((void*)(lp_sorting_x2dnetworks_applyComp), 3, 2);
lean_closure_set(v___x_21_, 0, v_head_19_);
lean_closure_set(v___x_21_, 1, v_x_16_);
v_x_15_ = v_tail_20_;
v_x_16_ = v___x_21_;
goto _start;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_sorting_x2dnetworks_DischargeCalculus(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
