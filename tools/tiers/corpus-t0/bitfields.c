struct s { unsigned a : 3; unsigned b : 5; signed c : 4; };
int main(void) {
  struct s v;
  v.a = 5; v.b = 17; v.c = -3;
  return v.a + v.b + v.c;   /* 5 + 17 - 3 = 19 */
}
