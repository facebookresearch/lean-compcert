volatile int vg = 3;
int main(void) { int a = vg; vg = a + 1; return vg; }
