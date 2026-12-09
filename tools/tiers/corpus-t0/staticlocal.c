extern int printf(const char *, ...);
static int counter(void) { static int n = 10; return n++; }
int main(void) {
  int s = 0;
  for (int i = 0; i < 4; i++) s += counter();
  printf("%d\n", s);
  return 0;
}
