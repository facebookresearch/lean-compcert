struct S { int a; long b; }; long *offp = &((struct S*)0)->b; int main(void){return 0;}
