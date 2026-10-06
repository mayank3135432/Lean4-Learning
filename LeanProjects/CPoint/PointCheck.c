#include <stdio.h>
#include <stdlib.h>

int main () {
    int p[] = {10, 20, 30};
    printf("_p = %p\n", p);
    printf("&p = %p\n", &p);

    printf("_p + 1 = %p\n", p + 1);
    printf("&p + 1 = %p\n", &(p) + 1);

    int hoho = 4;
    //int ss = *hoho;
    return 0;
}