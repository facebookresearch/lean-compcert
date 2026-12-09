struct S { int a; long b; }; char *offc = (char*)&((struct S*)16)->b; int main(void){return 0;}
