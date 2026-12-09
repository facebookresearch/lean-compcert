struct S { int a; long b; }; long off = (long)&((struct S*)0)->b; int main(void){return 0;}
