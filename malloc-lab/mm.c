/*
 * mm-naive.c - The fastest, least memory-efficient malloc package.
 *
 * In this naive approach, a block is allocated by simply incrementing
 * the brk pointer.  A block is pure payload. There are no headers or
 * footers.  Blocks are never coalesced or reused. Realloc is
 * implemented directly using mm_malloc and mm_free.
 *
 * NOTE TO STUDENTS: Replace this header comment with your own header
 * comment that gives a high level description of your solution.
 */

#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <unistd.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"





/*********************************************************
 * NOTE TO STUDENTS: Before you do anything else, please
 * provide your team information in the following struct.
 ********************************************************/
team_t team = {
    /* Team name */
    "ateam",
    /* First member's full name */
    "Harry Bovik",
    /* First member's email address */
    "bovik@cs.cmu.edu",
    /* Second member's full name (leave blank if none) */
    "",
    /* Second member's email address (leave blank if none) */
    ""};

/* single word (4) or double word (8) alignment */
#define ALIGNMENT 8

/* rounds up to the nearest multiple of ALIGNMENT */
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)

#define SIZE_T_SIZE (ALIGN(sizeof(size_t)))



// [1. 매크로]
// 1. 크기, 정렬
#define WSIZE      4                            // header/footer는 4바이트
#define DSIZE      8                            // 더블워드 = 정렬 단위(보통 8B)
#define CHUNKSIZE  (1<<12)                      // 힙 확장 기본 크기(4096)
#define MAX(x,y)    ((x)>(y) ? (x) : (y))       // 메모리 요청이 너무 작아도 최소 CHUNKSIZE만큼 늘리기 위해
// #define ALIGN_MASK (ALIGNMENT - 1)              // 비트 정렬마스크

// 2. 라벨(헤더/푸터) 읽고 쓰기
#define PACK(size, alloc) ((size) | (alloc))     // "블록 전체 크기(size)”와 “할당 여부(alloc: 0/1)”를 4바이트 한 칸에 합쳐 저장
#define GET(p)            (*(unsigned int *) (p))
#define PUT(p, val)       (*(unsigned int *) (p) = (val))

#define GET_SIZE(p) (GET(p) & ~0x7)                 // "사이즈" 추출
#define GET_ALLOC(p) (GET(p) & 0x1)                       // "할당" 추출 (맨 아래 1개의 비트)

// 3.  bp(payload 첫 바이트 포인터) 찾기 -> 라벨 위치 이용
#define HDRP(bp) ((char *)(bp) - WSIZE)                               // 헤더 주소: payload - 4바이트(푸터)
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)         // 푸터 주소: 전체 블록 크기 - 8바이트(헤더+푸터)
#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp) - WSIZE)))    // 다음 블록 주소(=헤더): 지금의 헤더  + 전체 사이즈 
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp) - DSIZE)))           // 이전 블록 주소(=푸터): BP  - 전체 사이즈


static void *last_bp;                       // [next-fit] 탐색 위치 시작점
static void *extend_heap(size_t words);
static size_t adjust_size(size_t size);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static void *coalesce(void *bp);



/*
 * mm_init - initialize the malloc package.
 */
// [2. 초기화]
static char *heap_listp = NULL;    // 힙 순회 시작점(= payload)

int mm_init(void){

    // 1. 16B 확보(padding + PH + PF + EH) & 예외 처리
    if((heap_listp = mem_sbrk(4*WSIZE)) == (void *)-1) return -1;

    // 2. 4칸 세팅(주소(어디에), 값(무엇을))
    PUT(heap_listp, 0);                                // padding (처음 시작점, 값 0)
    PUT(heap_listp + (1*WSIZE), PACK(DSIZE, 1));      // PH(padding 다음, P 전체 블록 사이즈 8 & 할당 )
    PUT(heap_listp + (2*WSIZE), PACK(DSIZE, 1));      // PF(PH 다음, P 전체 블록 사이즈 8 & 할당 )
    PUT(heap_listp + (3*WSIZE), PACK(0, 1));          // EH(PF 다음, P 전체 블록 사이즈 8 & 할당)

    // 3. 순회 시작점: "프로로그의 payload"
    heap_listp += (2*WSIZE);
    #ifdef NEXT_FIT
    last_bp = heap_listp;                          // [next_fit]
    #endif

    // 4. 첫 free 블록 만들기
    if(extend_heap(CHUNKSIZE/WSIZE) == NULL) return -1;

    return 0;           // 초기화 성공
}

// [3. 힙 확장]
static void *extend_heap(size_t words){

    // 1. 변수 선언
    char *bp;                  // payload 시작점
    size_t size;               // 얼마나 늘릴지

    // 2. 8B 정렬 (요청 크기 항상 짝수로 맞춤)
    size = (words % 2) ? (words+1)*WSIZE : words*WSIZE;  // 홀수: words+1, 짝수: words
    
    // 3. 힙 size만큼 확장(mem_sbrk 호출) & 예외 처리
    if ((long)(bp = mem_sbrk(size)) == -1) return NULL;
    
    // 4. 새 free block의 헤더, 푸터, EH 생성
    PUT(HDRP(bp), PACK(size, 0));                   // header: 크기=size, free=0(비할당) -> 옛 에필로그 헤드 덮어씀
    PUT(FTRP(bp), PACK(size, 0));                   // footer: 동일
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));           // 새 에필로그(힙 끝 표시)

    // 5. 앞 블록이 free -> 합치기
    return coalesce(bp);
}


/*
 * mm_malloc - Allocate a block by incrementing the brk pointer.
 *     Always allocate a block whose size is a multiple of the alignment.
 */

// [5-1. 정렬 + 최소 크기 보장]
static size_t adjust_size(size_t size){
    if(size == 0) return 0;     
    if(size <= DSIZE) return 2*DSIZE;                     // 최소 16B
    return DSIZE *((size + DSIZE + (DSIZE-1)) / DSIZE);     // 8의 배수로 올림
}

// [5-2. 배치: first/next fit -> malloc 헬퍼]
static void *find_fit(size_t asize){
    void *bp;

    #ifdef FIRST_FIT
    // header 다음 블록부터 ~ 에필로그 전(size = 0)까지 검사, 한 블록 검사 끝나면 다음 블록으로
    for(bp = NEXT_BLKP(heap_listp); GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)){
        // 이 블록이 free(alloc=0) 이고, 크기가 asize 이상이면 OK
        if(!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            return bp;                        // 빈방 발견
        }
    }
    return NULL;                             // 못 찾음

    #elif defined(NEXT_FIT)
    // 1) last_bp ~ 에필로그 전까지(size = 0)(끝)
    for(bp = NEXT_BLKP(last_bp); GET_SIZE(HDRP(bp)) != 0; bp = NEXT_BLKP(bp)){
        // 이 블록이 free(alloc=0) 이고, 크기가 asize 이상이면 OK
        if(!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            return bp;                        // 빈방 발견
        }
    }
    // 2) 시작 ~ last_bp 직전
    for(bp = heap_listp; bp <= last_bp; bp = NEXT_BLKP(bp)){
        if(!GET_ALLOC(HDRP(bp)) && (asize <= GET_SIZE(HDRP(bp)))) {
            return bp;                        // 빈방 발견
        }
    }
    return NULL;                             // 못 찾음
    #endif
}

// [5-3. 분할 -> malloc 헬퍼]
static void place(void *bp, size_t asize){
    // 1. 빈방 전체 크기
    size_t csize = GET_SIZE(HDRP(bp));
    
    // 2. '빈방 >= 16B' -> 분할
    if (csize - asize >= 2*DSIZE) {
        PUT(HDRP(bp), PACK(asize, 1));            // 2-1. 앞부분: 할당 블록
        PUT(FTRP(bp), PACK(asize, 1));

        void *next = NEXT_BLKP(bp);               // 2-2. 뒷 부분: 새 free 블록
        size_t remain = csize - asize;
        PUT(HDRP(next), PACK(remain, 0));           
        PUT(FTRP(next), PACK(remain, 0));
    }
    // 3. '빈방 < 16B' -> 분할X 통째로 주기 (스플린터 방지)
    else{
        PUT(HDRP(bp), PACK(csize, 1));            
        PUT(FTRP(bp), PACK(csize, 1));
    }

}

// [5. 블록 할당]
void *mm_malloc(size_t size)
{
    // 1. 예외 처리
    if(!size) return NULL;
    
    // 2. 변수 선언
    size_t asize = adjust_size(size);           // 실제 블록 크기
    size_t extendsize;
    void *bp;                 // asize 이상인 free 블록을 찾으면 그 payload 포인터(bp) 반환

    // 3. 맞는 free 블록 있으면: place -> bp 반환
    if((bp = find_fit(asize)) != NULL){
        place(bp, asize);         // 찾으면 배치(-> 남으면 split)
        
        #ifdef NEXT_FIT
        last_bp = bp;
        #endif
        
        return bp;                // payload 포인터 반환
    }
    
    // 4. 없으면: 힙 확장 -> place -> bp 반환
    extendsize = MAX(asize, CHUNKSIZE);           // 새로 붙일 블록 크기 정하기
    if((bp = extend_heap(extendsize / WSIZE)) == NULL) return NULL;               // -> 그 크기만큼 힙 확장

    place(bp, asize);                                    // 사이즈만큼 할당 -> IF, 충분히 공간 남으면 split
    
    #ifdef NEXT_FIT
    last_bp = bp;
    #endif
    
    return bp;                                           // bp 포인터 반환
}


    // int newsize = ALIGN(size + SIZE_T_SIZE);
    // void *p = mem_sbrk(newsize);
    // if (p == (void *)-1)
    //     return NULL;
    // else
    // {
    //     *(size_t *)p = size;
    //     return (void *)((char *)p + SIZE_T_SIZE);
    // }

/*
 * mm_free - Freeing a block does nothing.
 */
// [4-1. free 함수]
void mm_free(void *bp){

    if (!bp) return;

    // 1. 내가 돌려줄 블록의 '현재 크기'를 헤더에서 읽음
    size_t size = GET_SIZE(HDRP(bp));

    //2.  헤더/푸터 free block 표시
    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));

    // 3. IF, 앞 뒤 free -> 합치기
    coalesce(bp);
}


//[4-2. 합치기]
static void *coalesce(void *bp){
    // 1. 이웃 블록 상태 확인
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));    // 이전 블록의 'footer' 보고 상태 확인
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));    // 다음 블록의 'header' 보고 상태 확인
    size_t size = GET_SIZE(HDRP(bp));                      // 현재 블록 크기

    // 2. 합치기
    // CASE 1) 둘 다 free X -> 반환
    if(prev_alloc && next_alloc) {
    
    #ifdef NEXT_FIT
    // last_bp = bp;
    last_bp = heap_listp;
    #endif
    
    return bp;
    }

    // CASE 2) next만 free -> 현재 + next
    else if(prev_alloc && !next_alloc) {
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));     // 전체 크기 증가
        PUT(HDRP(bp), PACK(size, 0));              // 새 header
        PUT(FTRP(bp), PACK(size, 0));              // 새 footer
    }

    // CASE 3) prev만 free -> 현재 + prev
    else if(!prev_alloc && next_alloc) {
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));     // 전체 크기 증가
        PUT(FTRP(bp), PACK(size, 0));              // 새 footer
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));   // 새 header (=prev의 헤더)
        bp = PREV_BLKP(bp);                        // 새 시작점: Prev
    
    }

    // CASE 4) 둘 다 free -> prev + 현재 + next
    else {
        size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));     // 전체 크기 증가
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));                                   // 새 header (=prev의 헤더)
        PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));                                   // 새 footer
        bp = PREV_BLKP(bp);                                                        // 새 시작점`: Pre
    }

    #ifdef NEXT_FIT
    // last_bp = bp;
    last_bp = heap_listp;
    #endif

    return bp;

}


/*
 * mm_realloc - Implemented simply in terms of mm_malloc and mm_free
 */
// 변경) 현재, 새로 필요한 크기 계산 -> 축소(즉시 반환) or 확장(next 이웃 free-> 제자리 확장) or 새로 malloc
void *mm_realloc(void *ptr, size_t size){

    // 1. 변수 선언
    void *oldptr = ptr;               // 현재 블록 주소
    void *newptr;                     // 새 블록 주소

    // 2. 블록 크기 계산 
    size_t originsize = GET_SIZE(HDRP(oldptr));      // 현재
    size_t newsize = size + DSIZE;                   // 새 할당 크기(요청 크기 + 오버헤드)

    // 3. IF, 할당 블록 크기 같거나 작음 -> 복사 없이 즉시 반환
    if(newsize <= originsize) return oldptr;

       // 4. IF, 할당 블록이 더 큼 -> 확장 필요
       else {
          // 4-1. IF, NEXT 블록 free & 필요 크기 충분
          size_t addsize = originsize + GET_SIZE(HDRP(NEXT_BLKP(oldptr)));        // 필요 크기: 현재+NEXT 블록크기
          if(!GET_ALLOC(HDRP(NEXT_BLKP(oldptr))) && (newsize <= addsize)) {       // IF, NEXT 블록 free & 필요 크기 충분
            PUT(HDRP(oldptr), PACK(addsize, 1));                                  // 헤더 갱신  
            PUT(FTRP(oldptr), PACK(addsize, 1));                                  // 푸터 갱신
            return oldptr;                                                        // 그대로 반환
           }
           
           // 4-2. IF, 충분 X
            else{
                newptr = mm_malloc(newsize);                 // 새 블록 할당
                if(newptr == NULL) return NULL;              
                memmove(newptr, oldptr, newsize);            // newsize 바이트 복사
                mm_free(oldptr);                             // 예전 블록 free
                return newptr;                               // 새주소 반환
            }
        }
}




// // 기존) 항상 새로 할당 -> 복사 -> 기존 블록 해제
// void *mm_realloc(void *ptr, size_t size)
// {
//     // 1. 필요 변수
//     void *oldptr = ptr;                // 기존 블록 포인터
//     void *newptr;                      // 새 블록 포인터
//     size_t copySize;                   // 복사할 바이트 수

// //    2. 원하는 크기의 블록 확보 
//     newptr = mm_malloc(size);          
//     if (newptr == NULL)                // -> 실패: NULL
//         return NULL;

//     copySize = *(size_t *)((char *)oldptr - SIZE_T_SIZE);

// //    3. 새 블록이 더 작으면 -> 그 크기만 복사
//     if (size < copySize)
//         copySize = size;

//     memcpy(newptr, oldptr, copySize);     // 내용을 새 블록으로 복사
//     mm_free(oldptr);                      // 예전 블록 반납
//     return newptr;                        // 새 블록 주소 반환
// }

