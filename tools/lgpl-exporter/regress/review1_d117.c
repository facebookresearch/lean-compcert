struct S { int a; long b; }; struct T { long x; } t = { (long)&((struct S*)0)->b }; int main(void){return 0;}
