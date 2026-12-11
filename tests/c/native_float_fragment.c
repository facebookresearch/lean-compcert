/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 *
 * Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).
 */

/* Native smoke coverage for the pool-free scalar SSE printer fragment.
   Keep this test self-checking: the native harness compares exit status with
   CompCert and does not need floating-point varargs support. */

double input_d = 6.25;
double input_e = 2.0;
float input_f = 1.5f;
float input_g = 4.0f;
int input_i = -7;
long input_l = 1234567L;

double output_d;
float output_f;
int output_i;
long output_l;

int main(void)
{
  double d = input_d;
  double e = input_e;
  float f = input_f;
  float g = input_g;

  output_d = ((d + e) * 2.0 - 0.5) / 4.0;
  if (output_d != 4.0) return 1;

  output_f = ((f + g) * 2.0f - 1.0f) / 2.0f;
  if (output_f != 5.0f) return 2;

  output_d = d / e;
  if (output_d != 3.125) return 8;
  output_f = g / f;
  if (output_f != 2.6666667461395263671875f) return 9;

  output_i = (int)d + (int)f;
  if (output_i != 7) return 3;

  output_l = (long)d + input_l;
  if (output_l != 1234573L) return 4;

  output_f = (float)input_i;
  if (output_f != -7.0f) return 13;
  output_f = (float)input_l;
  if (output_f != 1234567.0f) return 14;
  output_l = (long)f;
  if (output_l != 1L) return 15;

  output_d = (double)input_i + (double)input_l;
  if (output_d != 1234560.0) return 5;

  output_f = (float)d;
  output_d = (double)output_f;
  if (output_d != 6.25) return 6;

  output_d = __builtin_fmax(d, e);
  if (output_d != 6.25) return 10;
  output_d = __builtin_fmin(d, e);
  if (output_d != 2.0) return 11;

  output_d = d * 0.0;
  output_f = f * 0.0f;
  if (output_d != 0.0 || output_f != 0.0f) return 12;

  if (!(d > e) || !(f < g) || d == e || f == g) return 7;
  return 0;
}
