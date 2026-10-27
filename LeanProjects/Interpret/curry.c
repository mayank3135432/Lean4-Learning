#include<stdio.h>

//typedef int (*int_func_int)(int);

/* 
int (*add (int x)) (int) {
    int addx(int y){
        return(x+y);
    }
    return(&addx);
}

int main(){
    printf("%d\n",add(3)(4));
    return 0;
} */

#include<stdio.h>

//typedef int (*int_func_int)(int);


int (*add (int x)) (int) {
    int addx(int y){
        return(x+y);
    }
    return(&addx);
}

int add1(int y){
        return(1+y);
}



int main(){
    int* pfunc = &add1;
    int hhh = pfunc(3)
    printf("%d\n", &((*pfunc)(2)));
    return 0;
}