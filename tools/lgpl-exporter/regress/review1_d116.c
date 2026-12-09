struct S { int a; struct { char c; int d; } in; }; unsigned long o2 = (unsigned long)&((struct S*)0)->in.d; int main(void){return 0;}
