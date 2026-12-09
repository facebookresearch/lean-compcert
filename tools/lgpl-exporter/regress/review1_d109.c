int g; int *p = 1 ? &g : &g + (&g == &g); int main(void){return 0;}
