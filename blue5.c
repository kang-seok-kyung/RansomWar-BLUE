#define FUSE_USE_VERSION 35
#define MAX_BLOCKED_PIDS 100
#define FREQUENCY_LIMIT 10 // 10회를 기준치로 제한
#define FREQUENCY_WINDOW 1 // 1초
#define MAX_TRACKED_PATHS 100
#define TARGET_BACKUP_DIR "target_backup"
#define FILE_ENTROPY_THRESHOLD 7.2f
#define ENTROPY_SAMPLE_RATE 10
#define BEHAVIOR_ENTROPY_THRESHOLD 0.85f
#define BEHAVIOR_WINDOW_SIZE 100
#define MAX_PATH_LENGTH 256

#include <fuse3/fuse.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <dirent.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <time.h>
#include <pthread.h>
#include <limits.h>
#include <math.h>
#include <signal.h>
#include <sys/wait.h>
#include <sys/time.h>

struct frequency_entry {
    char exe_path[PATH_MAX]; // 실행 파일 경로를 저장
    int count;
    time_t start_time;
};

typedef struct {
    char operation[16];
    char path[MAX_PATH_LENGTH];
    time_t timestamp;
    long timestamp_usec;
    size_t size;
} OperationRecord;

typedef struct {
    OperationRecord records[BEHAVIOR_WINDOW_SIZE];
    int count;
    pthread_mutex_t lock;
} BehaviorWindow;

static time_t fake_time; // 미끼 파일의 시간을 설정할 변수
static int base_fd = -1;

// FUSE 자신의 PID 및 그룹 ID
static pid_t g_fuse_pid = 0;
static pid_t g_fuse_pgid = 0;

static pid_t blocked_pids[MAX_BLOCKED_PIDS] = {0}; // PID 차단용 배열
static char blocked_exe_paths[MAX_BLOCKED_PIDS][PATH_MAX];  // 경로 차단용 배열
static struct frequency_entry g_freq_table[MAX_TRACKED_PATHS]; // 빈도를 관리하기 위한 테이블
static pthread_mutex_t g_pid_mutex = PTHREAD_MUTEX_INITIALIZER;

// 엔트로피 로그 및 복구 관련 전역 변수 --------------------------------------------------------------
static FILE *logfile = NULL;
static char backend_dir_path[PATH_MAX] = {0};
static char target_backup_path[PATH_MAX] = {0};
static char log_file_path[PATH_MAX] = {0};
static char file_entropy_log_path[PATH_MAX] = {0};
static char behavior_entropy_log_path[PATH_MAX] = {0};
static unsigned long write_counter = 0;
static int restore_in_progress = 0;
static pthread_mutex_t restore_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t log_lock = PTHREAD_MUTEX_INITIALIZER;
static BehaviorWindow behavior_window;

// 로그 파일 매크로
#define LOG_DEBUG(fmt, ...) do { \
    pthread_mutex_lock(&log_lock); \
    if (logfile) { \
        fprintf(logfile, "[DEBUG] " fmt "\n", ##__VA_ARGS__); \
        fflush(logfile); \
    } \
    pthread_mutex_unlock(&log_lock); \
} while(0)

// 함수 선언부 (forward declarations)
static void get_relative_path(const char *path, char *relpath);
static float calculate_file_entropy(const char *buf, size_t size);
static void update_file_entropy_log(const char *path, float entropy);
static float calculate_behavior_entropy(BehaviorWindow *win);
static void update_behavior_entropy_log(float entropy);
static void record_operation(const char *operation, const char *path, size_t size);
static int initialize_target_backup(const char *target_dir);
static void *async_restore_from_target_backup(void *arg);
static void trigger_restore(void);
static int copy_file_complete(const char *src, const char *dst);
static int count_files_in_dir(const char *dirpath);
static void kill_red_team_processes(void);
static int remove_directory_recursive(const char *path);

// 상대경로 / 실행파일 경로 ------------------------------------------------------------------------------------------------

// FUSE 내부 경로("/a.txt")를 base_fd 기준 상대경로로 변환
static void get_relative_path(const char *path, char *relpath) {
    if (strcmp(path, "/") == 0 || strcmp(path, "") == 0) {
        strcpy(relpath, ".");
    } else {
        if (path[0] == '/')
            path++;
        strncpy(relpath, path, PATH_MAX);
        relpath[PATH_MAX - 1] = '\0';
    }
}

// /proc/<pid>/exe 에서 대상 PID의 실행 파일 실제 경로 얻기
static int get_executable_path(pid_t pid, char *buf, size_t buflen) {
    char proc_path[64];  // "/proc/1234/exe" 등의 경로 담을 버퍼
    snprintf(proc_path, sizeof(proc_path), "/proc/%d/exe", pid);
    // proc_path에 "/proc/<pid>/exe" 문자열 생성

    ssize_t len = readlink(proc_path, buf, buflen - 1);
    // readlink: 심볼릭 링크가 가리키는 실제 경로를 읽어옴
    //  - proc_path: "/proc/<pid>/exe" 경로
    //  - buf: 실행 파일 경로를 저장할 버퍼
    //  - buflen - 1: 마지막에 널 문자('\0')를 넣기 위해 1바이트 여유

    if (len == -1) {  // readlink 실패 시
        return 0;  // 0: 실패 (False)
    }

    buf[len] = '\0';  // 문자열 끝에 널 문자 추가
    return 1;  // 1: 성공 (True)
}

// 화이트리스트나 미끼파일인지 확인 ------------------------------------------------------------------------------------------------

// 화이트리스트인지 확인(새롭게 추가했음)
static int is_in_whitelist(const char *path) {
    if (path == NULL) return 0;

    // 화이트리스트 목록
    const char *whitelist[] = {
        "nautilus",      // 파일 탐색기
        "gnome-shell",   // 데스크탑 환경
        "systemd",       // 시스템 데몬
        "bash",          // 쉘
        "soffice",       // 오피스
        "totem",         // 동영상 플레이어
        "file-roller",   // 압축 관리자
        "firefox",       // 웹 브라우저
        "code",          // VS Code
        "vim",           // VIM 에디터
        "python",        // Python 인터프리터 (python3 포함)
        "gcc",           // 컴파일러
        "git",           // 버전 관리 시스템
        "zip",           // 압축 도구
        "sqlite3",       // DB 도구
        "blue5",         // 자기 자신

        NULL // 배열 끝
    };

    // 경로에 화이트리스트 키워드가 포함되어 있는지 확인
    for (int i = 0; whitelist[i] != NULL; i++) {
        if (strstr(path, whitelist[i]) != NULL) {
            return 1; // 화이트리스트임
        }
    }

    return 0; // 화이트리스트가 아님
}

// 미끼 파일 목록(test_0.txt, test_01.docx, test_990.c, test_991.hwp)
int is_fishing(const char* relpath) {
    if (strcmp(relpath, "test_0.txt") == 0) return 1;
    if (strcmp(relpath, "test_01.docx") == 0) return 1;
    if (strcmp(relpath, "test_990.c") == 0) return 1;
    if (strcmp(relpath, "test_991.hwp") == 0) return 1;
    return 0;
}

// 심볼/문자열 검사 -----------------------------------------------------------------------------------------------------

// 의심 키워드 목록 (AES, EVP, crypto, sodium, RSA, CBC, CTR, encrypt, decrypt 등)
static const char *suspicious_keywords[] = {
    "AES", "EVP", "crypto", "sodium", "RSA",
    "CBC", "CTR", "encrypt", "Encrypt", "decrypt", "Decrypt",
    NULL  // 배열 마지막 표시용 NULL
};

// 한 line에 의심 키워드가 포함되어 있는지 검사
static int line_has_suspicious_keyword(const char *line) {
    for (int i = 0; suspicious_keywords[i] != NULL; i++) {
        if (strstr(line, suspicious_keywords[i]) != NULL) {
            return 1;
        }
    }
    return 0;
}

// 명령어를 popen으로 실행, line_has_suspicious_keyword()로 의심 키워드 검사
static int run_and_check_output(const char *command) {
    FILE *fp = popen(command, "r");  // command를 쉘에서 실행 후, 읽기 모드로 파이프 오픈
    if (fp == NULL) {  // popen 실패 시
        return 0;  // 검사 실패는 "악성 아님"으로 처리
    }

    char line[512];  // 출력 한 line씩 읽을 버퍼
    while (fgets(line, sizeof(line), fp) != NULL) {  // 출력 한 line씩 읽기
        if (line_has_suspicious_keyword(line)) {  // 해당 line에 의심 키워드 있으면
            pclose(fp);  // 파이프 닫고
            return 1;  // 1: 의심 키워드 발견 (악성)
        }
    }
    pclose(fp);  // 끝까지 읽고 의심 키워드 없으면 파이프 닫고
    return 0;  // 0: 악성 아님
}

// PID 기준으로 실행파일에 대해 nm/strings 기반 심볼/문자열 검사
static int is_malicious_by_symbol(pid_t pid) {
    char exec_path[PATH_MAX];  // 실행 파일 경로
    char command[PATH_MAX + 128];  // nm/strings 실행용 명령어 문자열

    if (!get_executable_path(pid, exec_path, sizeof(exec_path))) {
        // 위 한 줄: /proc/<pid>/exe를 통해 실행 파일 경로 얻기 실패 시
        return 0;  // 경로 얻지 못한 경우 "악성 아님" 처리
    }

    // 1) nm -D 로 동적 심볼 검사
    snprintf(command, sizeof(command),
             "nm -D '%s' 2>/dev/null", exec_path);
    if (run_and_check_output(command)) {
        fprintf(stderr,
                "[OPEN] {SYMBOL} Suspicious SYMBOLS found in %s (pid=%d)\n",
                exec_path, pid);
        return 1;  // 1: 악성으로 판단
    }

    // 2) strings 로 바이너리 내 문자열 검사
    snprintf(command, sizeof(command),
             "strings '%s' 2>/dev/null", exec_path);  // strings <실행파일>
    if (run_and_check_output(command)) {  // strings 출력에서 의심 키워드 발견 시
        fprintf(stderr,
                "[OPEN] {SYMBOL} Suspicious STRINGS found in %s (pid=%d)\n",
                exec_path, pid);
        return 1;  // 1: 악성으로 판단
    }

    return 0;  // 1) 2) 둘 다 통과하면 0: 악성 아님
}

// 매직넘버 무결성 검사 -------------------------------------------------------------------------------------------------

// 매직넘버/헤더 보호 대상 확장자 목록
static const char *protected_exts[] = {
    "ppt", "pptx",
    "doc", "docx",
    "xls", "xlsx",
    "pdf",
    "hwp", "hwpx",
    "mp3",
    "jpg", "jpeg",
    "png", "bmp",
    "exe", "dll",
    "zip",
    "db", "sqlite",
    NULL
};

// path 에서 확장자만 뽑아서 보호 대상인지 확인
static int is_protected_file(const char *path) {
    const char *dot = strrchr(path, '.');   // 마지막 '.' 위치
    if (!dot || *(dot + 1) == '\0')
        return 0;                           // 확장자 없음

    const char *ext = dot + 1;              // '.' 다음부터가 확장자

    for (int i = 0; protected_exts[i] != NULL; i++) {
        if (strcasecmp(ext, protected_exts[i]) == 0) {
            return 1;                       // 보호할 확장자
        }
    }
    return 0;
}

// write 요청이 파일 앞 8바이트(매직넘버 영역)를 덮는지 여부
static int is_magic_area_overwrite(int fd, off_t offset, size_t size) {
    struct stat st;
    if (fstat(fd, &st) == -1) {  // fd에 대한 파일 상태 정보 가져오기
        // 상태 알 수 없으면 "탐지 X" 로 처리
        return 0;
    }

    // 새 파일 처음 쓰는 경우는 정상 동작으로 인정
    if (st.st_size == 0) {  // 기존 파일 내용이 없는 경우
        return 0;  // 매직넘버 개념 자체가 없다고 보고 패스
    }

    // 매직 넘버 영역 [0,8) 와 [offset, offset+size) 가 겹치면 매직넘버 수정 시도로 판단
    off_t start = offset;  // 이번 write의 시작 위치
    off_t end = offset + (off_t)size;  // 이번 write의 끝 위치
    if (start < 8 && end > 0) {  // [0,8) 구간과 겹치면
        return 1;  // 1: 매직넘버 영역 덮음(악성 의심)
    }

    return 0;  // 0: 매직넘버 영역은 건드리지 않음
}

// 빈도 기반 탐지 --------------------------------------------------------------------------------------------------------------
int check_frequency_limit(pid_t child_pid) {
    // 프로세스의 실행 파일 경로를 current_path에 저장
    char current_path[PATH_MAX];
    if (!get_executable_path(child_pid, current_path, sizeof(current_path))) {
        return 0; // 경로를 못 구하면 검사 불가(보통은 이미 죽은 프로세스임)
    }

    int detected = 0;
    time_t now = time(NULL); // 탐지 기준 시간 측정
    pthread_mutex_lock(&g_pid_mutex); // Race Condition 방지

    int i;
    int idx = -1;
    int empty_idx = -1;

    for (i = 0; i < MAX_TRACKED_PATHS; i++) {
        // 테이블에 해당 실행 파일 경로가 이미 존재하는지 확인
        if (strcmp(g_freq_table[i].exe_path, current_path) == 0) {
            idx = i;
            break;
        }
        // 동시에 빈자리의 인덱스를 저장
        if (g_freq_table[i].exe_path[0] == '\0' && empty_idx == -1) {
            empty_idx = i;
        }
    }

    // 이미 실행 파일 경로가 테이블에 존재하면 target을 그 위치로 설정하고,
    // 아니라면 빈 곳의 인덱스를 target으로 설정함
    int target = (idx != -1) ? idx : empty_idx;
    
    if (target != -1) { // 테이블이 꽉 찬 게 아닐 때
        if (g_freq_table[target].exe_path[0] == '\0') { // 신규 등록
            snprintf(g_freq_table[target].exe_path, PATH_MAX, "%s", current_path);  // 경로 복사
            g_freq_table[target].count = 1;
            g_freq_table[target].start_time = now;
        } else { // 기존 기록 업데이트
            if (now - g_freq_table[target].start_time <= FREQUENCY_WINDOW) { // 시간 윈도우 내의 재접근인 경우
                g_freq_table[target].count++;
                if (g_freq_table[target].count > FREQUENCY_LIMIT) { // 빈도 기준치를 넘은 경우
                    detected = 1;
                }
            } else { // 시간 윈도우가 지난 경우에는 재설정
                g_freq_table[target].start_time = now;
                g_freq_table[target].count = 1;
            }
        }
    }
    pthread_mutex_unlock(&g_pid_mutex);
    return detected;
}

// PID 및 실행 파일 경로 기반 블랙리스트 추가 ---------------------------------------------------------------------------------------

// PID 블랙리스트 추가
static int add_pid_to_blacklist(pid_t pid) {
    if (pid <= 1) return 0;  // init 같은 시스템 프로세스는 추가하지 않음

    pthread_mutex_lock(&g_pid_mutex);
    // 이미 들어 있을 경우에는 추가하지 않음
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_pids[i] == pid) {
            pthread_mutex_unlock(&g_pid_mutex);
            return 0; // 이미 등록된 PID
        }
    }

    // 비어 있는 곳에 새로 추가
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_pids[i] == 0) {
            blocked_pids[i] = pid;
            pthread_mutex_unlock(&g_pid_mutex);
            fprintf(stderr, "[ADD] PID added to blacklist: %d\n", pid);
            return 1;  // 추가 성공
        }
    }

    pthread_mutex_unlock(&g_pid_mutex);
    return -1;  // 배열이 꽉 찬 경우
}

// 실행 파일 경로 블랙리스트 추가
int add_exe_path_to_blacklist(const char *path) {
    if (path == NULL || strlen(path) == 0) return 0; // path가 비어 있을 경우

    pthread_mutex_lock(&g_pid_mutex); // Race Condition 방지
    // 이미 들어 있을 경우에는 추가하지 않음
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (strcmp(blocked_exe_paths[i], path) == 0) {
            pthread_mutex_unlock(&g_pid_mutex);
            return 0; // 이미 등록된 실행 파일 경로
        }
    }
    // 비어 있는 곳에 새로 추가
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_exe_paths[i][0] == '\0') {
            strncpy(blocked_exe_paths[i], path, PATH_MAX - 1);
            pthread_mutex_unlock(&g_pid_mutex);
            fprintf(stderr, " [ADD] path added to blacklist: %s\n", path);
            return 1; // 추가 성공
        }
    }

    pthread_mutex_unlock(&g_pid_mutex);
    return -1;
}

// 현재 PID의 실행 파일 경로가 블랙리스트에 있는지 확인
int is_exe_blocked(pid_t pid) {
    char current_exe[PATH_MAX];
    // 경로를 못 구하면 검사 불가(보통은 이미 죽은 프로세스임)
    if (!get_executable_path(pid, current_exe, sizeof(current_exe))) return 0;

    pthread_mutex_lock(&g_pid_mutex); // Race Condition 방지
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_exe_paths[i][0] == '\0') continue; // 빈 곳이면 넘어감
        
        // 경로 일치 여부 확인
        if (strcmp(blocked_exe_paths[i], current_exe) == 0) {
            pthread_mutex_unlock(&g_pid_mutex);
            return 1;
        }
    }
    pthread_mutex_unlock(&g_pid_mutex);
    return 0;
}

// 통합 차단 확인 (PID 검사 + 경로 검사)
int is_blocked(pid_t pid) {
    // PID 기반 검사
    pthread_mutex_lock(&g_pid_mutex);
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_pids[i] != 0 && blocked_pids[i] == pid) {
            pthread_mutex_unlock(&g_pid_mutex);
            return 1;
        }
    }
    pthread_mutex_unlock(&g_pid_mutex);

    // 경로 기반 검사
    if (is_exe_blocked(pid)) {
        return 1;
    }

    return 0;
}

// 탐지 시 블랙리스트 등록 및 복구 작업 수행 ---------------------------------------------------------------------------------------

void handle_detection(pid_t attacker_pid) {
    pid_t attacker_pgid = getpgid(attacker_pid);

    // FUSE 자신 보호
    if (attacker_pid == g_fuse_pid || attacker_pgid == g_fuse_pgid) {
        return;
    }

    // 공격자 PID를 블랙리스트에 추가
    add_pid_to_blacklist(attacker_pid);

    // 공격자의 실행 파일 경로를 블랙리스트에 추가
    char attacker_exe[PATH_MAX];
    if (get_executable_path(attacker_pid, attacker_exe, sizeof(attacker_exe))) {
        add_exe_path_to_blacklist(attacker_exe);
    }

    // 블랙리스트 등록 후 복구 함수 호출
    trigger_restore();
}

// 백업 및 복구 ----------------------------------------------------------------------------------------

// Red Team 프로세스 강제 종료
static void kill_red_team_processes(void) {
    LOG_DEBUG("[kill_red_team] Starting Red Team process termination...");
    
    // 1단계: 블랙리스트에 등록된 실행 파일 경로 기반으로 정확한 프로세스 종료
    pthread_mutex_lock(&g_pid_mutex);
    int killed_by_path = 0;
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_exe_paths[i][0] != '\0') {
            // pkill -9로 특정 실행 파일 경로에 해당하는 모든 프로세스 강제 종료
            char cmd[PATH_MAX + 64];
            int ret = snprintf(cmd, sizeof(cmd), "pkill -9 -f '%s' 2>/dev/null", blocked_exe_paths[i]);
            if (ret > 0 && (size_t)ret < sizeof(cmd)) {
                int result = system(cmd);
                if (result == 0) {
                    LOG_DEBUG("[kill_red_team] Killed processes matching path: %s", blocked_exe_paths[i]);
                    killed_by_path++;
                }
            }
        }
    }
    pthread_mutex_unlock(&g_pid_mutex);
    
    // 2단계: 블랙리스트에 등록된 PID 직접 종료 (좀비 프로세스 방지)
    pthread_mutex_lock(&g_pid_mutex);
    int killed_by_pid = 0;
    for (int i = 0; i < MAX_BLOCKED_PIDS; i++) {
        if (blocked_pids[i] > 1) {
            // SIGKILL으로 PID 직접 종료
            if (kill(blocked_pids[i], SIGKILL) == 0) {
                LOG_DEBUG("[kill_red_team] Killed blocked PID: %d", blocked_pids[i]);
                killed_by_pid++;
                // 좀비 프로세스 방지를 위한 waitpid(non-blocking) 호출
                waitpid(blocked_pids[i], NULL, WNOHANG);
            }
        }
    }
    pthread_mutex_unlock(&g_pid_mutex);
    
    // 프로세스 종료 후 300ms 대기 (커널 스케줄러 안정화)
    usleep(300000);
    
    LOG_DEBUG("[kill_red_team] Process termination complete:");
    LOG_DEBUG("[kill_red_team]   - By executable path: %d", killed_by_path);
    LOG_DEBUG("[kill_red_team]   - By PID: %d", killed_by_pid);
}

// 디렉터리 내 파일 개수 세기
static int count_files_in_dir(const char *dirpath) {
    DIR *dir = opendir(dirpath);
    if (!dir) return -1;

    int count = 0;
    struct dirent *entry;
    // 현재 디렉터리(.) 및 상위 디렉터리(..)를 제외한 파일/폴더 개수 카운트
    while ((entry = readdir(dir)) != NULL) {
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
            continue;
        count++;
    }

    closedir(dir);
    return count;
}

// 디렉터리 재귀적 삭제
static int remove_directory_recursive(const char *path) {
    DIR *d = opendir(path);
    if (!d) return -1;

    struct dirent *entry;
    int result = 0;

    // 하위 파일/폴더 순회
    while ((entry = readdir(d)) != NULL) {
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
            continue;

        // 전체 경로 구성 (현재 디렉터리 + 파일명)
        char fullpath[PATH_MAX];
        int ret = snprintf(fullpath, sizeof(fullpath), "%s/%s", path, entry->d_name);
        if (ret < 0 || (size_t)ret >= sizeof(fullpath)) {
            result = -1;
            continue;
        }

        // 파일/디렉터리 상태 확인
        struct stat st;
        if (stat(fullpath, &st) == -1) {
            result = -1;
            continue;
        }

        // 재귀적으로 하위 디렉터리 먼저 삭제 후 파일 삭제
        if (S_ISDIR(st.st_mode)) {
            if (remove_directory_recursive(fullpath) != 0)
                result = -1;
        } else {
            if (unlink(fullpath) != 0)
                result = -1;
        }
    }

    closedir(d);
    // 하위 내용이 모두 삭제된 후 현재 디렉터리 자체 삭제
    if (rmdir(path) != 0)
        result = -1;

    return result;
}

// 완전한 파일 복사
static int copy_file_complete(const char *src, const char *dst) {
    // 원본 파일 읽기 모드로 오픈
    int src_fd = open(src, O_RDONLY);
    if (src_fd < 0) return -1;

    // 원본 파일의 크기 및 권한 정보 저장
    struct stat src_stat;
    if (fstat(src_fd, &src_stat) == -1) {
        close(src_fd);
        return -1;
    }

    // 임시 파일 경로 생성 (원본 권한 유지를 위해 stat 사용)
    char tmppath[PATH_MAX];
    int dstlen = snprintf(tmppath, sizeof(tmppath), "%s.tmp", dst);
    if (dstlen < 0 || (size_t)dstlen >= sizeof(tmppath)) {
        close(src_fd);
        return -1;
    }

    // 임시 파일 생성 및 원본 권한 적용
    int dst_fd = open(tmppath, O_WRONLY | O_CREAT | O_TRUNC, src_stat.st_mode);
    if (dst_fd < 0) {
        close(src_fd);
        return -1;
    }

    // 8KB 버퍼를 사용하여 청크 단위로 파일 복사
    char buffer[8192];
    ssize_t total_written = 0;
    ssize_t bytes_read;

    // 원본 파일 전체 읽기 및 임시 파일에 쓰기
    while ((bytes_read = read(src_fd, buffer, sizeof(buffer))) > 0) {
        ssize_t bytes_written = 0;
        // 부분 쓰기 대응 (한 번에 전부 쓰이지 않을 수 있음)
        while (bytes_written < bytes_read) {
            ssize_t result = write(dst_fd, buffer + bytes_written,
                                 (size_t)(bytes_read - bytes_written));
            if (result <= 0) {
                close(src_fd);
                close(dst_fd);
                unlink(tmppath);
                return -1;
            }
            bytes_written += result;
            total_written += result;
        }
    }

    // 파일 크기가 정확히 복사되었는지 검증
    if (bytes_read < 0 || total_written != src_stat.st_size) {
        close(src_fd);
        close(dst_fd);
        unlink(tmppath);
        return -1;
    }

    // fsync로 임시 파일 데이터를 디스크에 강제 동기화 (복구 안정성 보장)
    if (fsync(dst_fd) == -1) {
        close(src_fd);
        close(dst_fd);
        unlink(tmppath);
        return -1;
    }

    close(src_fd);
    close(dst_fd);

    // 임시 파일을 원본 경로로 원자적(atomic) 이동
    if (rename(tmppath, dst) == -1) {
        unlink(tmppath);
        return -1;
    }

    return 0;
}

// 백업 초기화
static int initialize_target_backup(const char *target_dir) {
    (void)target_dir;
    LOG_DEBUG("[initialize_target_backup] Starting backup initialization...");

    // 현재 작업 디렉터리 얻기
    char cwd[PATH_MAX];
    if (getcwd(cwd, sizeof(cwd)) == NULL) {
        return -1;
    }

    // 백업 디렉터리 경로 생성 (cwd + ".backup_target")
    size_t cwd_len = strlen(cwd);
    size_t dir_len = strlen(TARGET_BACKUP_DIR);
    if (cwd_len + dir_len + 2 > sizeof(target_backup_path)) {
        return -1;
    }

    snprintf(target_backup_path, sizeof(target_backup_path),
             "%s/%s", cwd, TARGET_BACKUP_DIR);

    // 기존 백업 디렉터리가 있으면 재귀적으로 삭제
    struct stat st;
    if (stat(target_backup_path, &st) == 0) {
        int rm_result = remove_directory_recursive(target_backup_path);
        if (rm_result != 0) {
            // 계속 진행 (실패해도 새로 생성 시도)
        }
    }

    // 새로운 백업 디렉터리 생성
    if (mkdir(target_backup_path, 0755) == -1 && errno != EEXIST) {
        return -1;
    }

    printf("{BACKUP} Backup directory created successfully.\n");

    // 원본(backend) 디렉터리 오픈
    DIR *dir = opendir(backend_dir_path);
    if (!dir) {
        return -1;
    }

    // 백업 수행
    int backup_count = 0;
    int failed_count = 0;
    struct dirent *entry;
    size_t backend_len = strlen(backend_dir_path);
    size_t backup_len = strlen(target_backup_path);

    // 디렉터리 내 모든 파일 복사
    while ((entry = readdir(dir)) != NULL) {
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
            continue;

        // 경로 길이 검증 (버퍼 오버플로우 방지)
        size_t name_len = strlen(entry->d_name);
        if (backend_len + name_len + 2 > PATH_MAX ||
            backup_len + name_len + 2 > PATH_MAX) {
            failed_count++;
            continue;
        }

        char srcpath[PATH_MAX];
        char dstpath[PATH_MAX];
        snprintf(srcpath, sizeof(srcpath), "%s/%s", backend_dir_path, entry->d_name);
        snprintf(dstpath, sizeof(dstpath), "%s/%s", target_backup_path, entry->d_name);

        // 일반 파일만 백업 대상 (디렉터리는 제외)
        struct stat file_stat;
        if (stat(srcpath, &file_stat) == 0 && S_ISREG(file_stat.st_mode)) {
            if (copy_file_complete(srcpath, dstpath) == 0) {
                backup_count++;
            } else {
                failed_count++;
            }
        }
    }

    closedir(dir);

    // 백업 결과 로그 출력
    printf("{BACKUP} Initial backup completed: %d files backed up, %d failed.\n",
           backup_count, failed_count);
    LOG_DEBUG("[initialize_target_backup] Backup complete: %d files", backup_count);

    return 0;
}

// 비동기 복구 함수 (별도 스레드에서 실행)
static void *async_restore_from_target_backup(void *arg) {
    (void)arg;

    // 중복 복구 실행 방지 (이미 복구 중이면 즉시 반환)
    pthread_mutex_lock(&restore_lock);
    if (restore_in_progress) {
        pthread_mutex_unlock(&restore_lock);
        return NULL;
    }

    restore_in_progress = 1;
    pthread_mutex_unlock(&restore_lock);

    LOG_DEBUG("[async_restore] Starting restore process...");

    // 1단계: 공격 프로세스 강제 종료
    kill_red_team_processes();

    // 2단계: 백업 디렉터리 오픈
    DIR *backup_dir = opendir(target_backup_path);
    if (!backup_dir) {
        LOG_DEBUG("[async_restore] Cannot open backup directory");
        pthread_mutex_lock(&restore_lock);
        restore_in_progress = 0;
        pthread_mutex_unlock(&restore_lock);
        return NULL;
    }

    // 3단계: 백업 디렉터리의 모든 파일을 원본 디렉터리에 덮어쓰기
    struct dirent *entry;
    int restored_count = 0;
    int failed_count = 0;
    size_t backup_path_len = strlen(target_backup_path);
    size_t backend_path_len = strlen(backend_dir_path);

    // 디렉터리 내 모든 파일 복사
    while ((entry = readdir(backup_dir)) != NULL) {
        if (strcmp(entry->d_name, ".") == 0 || strcmp(entry->d_name, "..") == 0)
            continue;

        // 경로 길이 검증
        size_t name_len = strlen(entry->d_name);
        if (backup_path_len + name_len + 2 > PATH_MAX ||
            backend_path_len + name_len + 2 > PATH_MAX) {
            LOG_DEBUG("[async_restore] Path too long, skipping: %s", entry->d_name);
            failed_count++;
            continue;
        }

        char srcpath[PATH_MAX];
        char dstpath[PATH_MAX];
        snprintf(srcpath, sizeof(srcpath), "%s/%s", target_backup_path, entry->d_name);
        snprintf(dstpath, sizeof(dstpath), "%s/%s", backend_dir_path, entry->d_name);

        // 일반 파일만 복구 대상
        struct stat file_stat;
        if (stat(srcpath, &file_stat) != 0 || !S_ISREG(file_stat.st_mode))
            continue;

        // 백업본을 원본 디렉터리에 완전 복사 (손상된 파일 덮어쓰기)
        if (copy_file_complete(srcpath, dstpath) == 0) {
            restored_count++;
            LOG_DEBUG("[async_restore] Restored: %s (%ld bytes)",
                     entry->d_name, (long)file_stat.st_size);
        } else {
            failed_count++;
            LOG_DEBUG("[async_restore] Failed to restore: %s", entry->d_name);
        }
    }

    closedir(backup_dir);

    // 4단계: 복구 성공 여부 검증 및 로깅
    int backup_count = count_files_in_dir(target_backup_path);
    int target_count = count_files_in_dir(backend_dir_path);

    LOG_DEBUG("[async_restore] ==========================================");
    LOG_DEBUG("[async_restore] Backup: %d, Restored: %d, Failed: %d",
             backup_count, restored_count, failed_count);
    LOG_DEBUG("[async_restore] Current target file count: %d", target_count);

    if (backup_count > 0 && target_count >= (int)(backup_count * 0.9)) {
        LOG_DEBUG("[async_restore] Restore SUCCESS! Recovery rate: %.1f%%",
                 ((float)target_count / backup_count) * 100);
    } else {
        LOG_DEBUG("[async_restore] Restore rate: %.1f%%",
                 backup_count > 0 ? ((float)target_count / backup_count) * 100 : 0.0f);
    }

    // 복구 플래그 해제
    pthread_mutex_lock(&restore_lock);
    restore_in_progress = 0;
    pthread_mutex_unlock(&restore_lock);

    return NULL;
}

// 복구 트리거
static void trigger_restore(void) {
    pthread_t restore_thread;
    pthread_attr_t attr;

    pthread_attr_init(&attr);
    // DETACHED 상태로 설정 (스레드 종료 시 자동으로 리소스 정리)
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);

    // 백그라운드 스레드에서 비동기로 복구 시작
    if (pthread_create(&restore_thread, &attr, async_restore_from_target_backup, NULL) != 0) {
        LOG_DEBUG("ERROR: Failed to create restore thread");
    }

    pthread_attr_destroy(&attr);
}

// 엔트로피 -------------------------------------------------------------------------------------------------

// 파일 엔트로피 계산
static float calculate_file_entropy(const char *buf, size_t size) {
    if (size == 0) return 0.0f;

    // 256개 바이트 값 각각의 빈도 계산
    int freq[256] = {0};
    for (size_t i = 0; i < size; i++) {
        freq[(unsigned char)buf[i]]++;
    }

    // Shannon entropy = -∑ p(x) * log2(p(x))
    float entropy = 0.0f;
    for (int i = 0; i < 256; i++) {
        if (freq[i] > 0) {
            float p = (float)freq[i] / size;
            entropy -= p * log2f(p);
        }
    }

    return entropy;
}

// 파일 엔트로피 로그 업데이트
static void update_file_entropy_log(const char *path, float entropy) {
    FILE *fp = fopen(file_entropy_log_path, "a");
    if (!fp) return;

    // 타임스탬프와 함께 엔트로피 값 로깅
    time_t now = time(NULL);
    struct tm *tm_info = localtime(&now);
    char timestr[64];
    strftime(timestr, sizeof(timestr), "%Y-%m-%d %H:%M:%S", tm_info);

    fprintf(fp, "%s - %s - File Entropy: %.6f\n", timestr, path, entropy);
    fclose(fp);
}

// 행동 엔트로피 계산
static float calculate_behavior_entropy(BehaviorWindow *win) {
    if (win->count == 0) return 0.0f;

    // 1) operation 종류 빈도 계산 (open/write/read/unlink/create)
    int op_freq[10] = {0};
    for (int i = 0; i < win->count; i++) {
        if (strcmp(win->records[i].operation, "open") == 0) op_freq[0]++;
        else if (strcmp(win->records[i].operation, "write") == 0) op_freq[1]++;
        else if (strcmp(win->records[i].operation, "read") == 0) op_freq[2]++;
        else if (strcmp(win->records[i].operation, "unlink") == 0) op_freq[3]++;
        else if (strcmp(win->records[i].operation, "create") == 0) op_freq[4]++;
    }

    // Operation 엔트로피 계산
    float op_entropy = 0.0f;
    for (int i = 0; i < 10; i++) {
        if (op_freq[i] > 0) {
            float p = (float)op_freq[i] / win->count;
            op_entropy -= p * log2f(p);
        }
    }
    // 2) 접근 경로 첫 문자 빈도 계산 (경로 다양성 측정)
    int path_freq[256] = {0};
    for (int i = 0; i < win->count; i++) {
        unsigned char first_char = (unsigned char)win->records[i].path[0];
        path_freq[first_char]++;
    }

    float path_entropy = 0.0f;
    for (int i = 0; i < 256; i++) {
        if (path_freq[i] > 0) {
            float p = (float)path_freq[i] / win->count;
            path_entropy -= p * log2f(p);
        }
    }

    // 3) 시간 간격 엔트로피 계산 (타임스탬프 기반 작업 시간 패턴 분석)
    if (win->count > 1) {
        int interval_freq[100] = {0};
        for (int i = 1; i < win->count; i++) {
            // 연속된 두 operation 사이의 시간 차이 측정
            long interval = win->records[i].timestamp - win->records[i-1].timestamp;
            if (interval >= 0 && interval < 100) {
                interval_freq[interval]++;
            }
        }

        float interval_entropy = 0.0f;
        for (int i = 0; i < 100; i++) {
            if (interval_freq[i] > 0) {
                float p = (float)interval_freq[i] / (win->count - 1);
                interval_entropy -= p * log2f(p);
            }
        }

        // 가중평균: operation(50%) + path(30%) + timing(20%)
        return op_entropy * 0.5f + path_entropy * 0.3f + interval_entropy * 0.2f;
    }

    // timing 데이터 부족 시: operation(60%) + path(40%)
    return op_entropy * 0.6f + path_entropy * 0.4f;
}

// 행동 엔트로피 로그 업데이트
static void update_behavior_entropy_log(float entropy) {
    FILE *fp = fopen(behavior_entropy_log_path, "a");
    if (!fp) return;

    // 타임스탬프와 함께 엔트로피 값 기록
    time_t now = time(NULL);
    struct tm *tm_info = localtime(&now);
    char timestr[64];
    strftime(timestr, sizeof(timestr), "%Y-%m-%d %H:%M:%S", tm_info);

    fprintf(fp, "%s - Behavior Entropy: %.6f\n", timestr, entropy);
    fclose(fp);

    LOG_DEBUG("[behavior_entropy] Entropy: %.6f", entropy);
}

// 행동 기록 추가 및 엔트로피 검사
static void record_operation(const char *operation, const char *path, size_t size) {
    pthread_mutex_lock(&behavior_window.lock);

    // 윈도우가 가득 차면 엔트로피 계산 후 절반 슬라이드
    if (behavior_window.count >= BEHAVIOR_WINDOW_SIZE) {
        // 마지막 100개 operation의 엔트로피 계산
        float entropy = calculate_behavior_entropy(&behavior_window);
        update_behavior_entropy_log(entropy);

        // 엔트로피 임계값(7.0) 초과 시 로그 기록 및 복구
        if (entropy >= BEHAVIOR_ENTROPY_THRESHOLD) {
            pthread_mutex_lock(&log_lock);
            if (logfile) {
                // 상세 로그: 엔트로피 값, 임계값, 최근 10개 operation 기록
                fprintf(logfile, "!!! HIGH BEHAVIOR ENTROPY: %.6f (threshold: %.6f)\n",
                       entropy, BEHAVIOR_ENTROPY_THRESHOLD);
                fprintf(logfile, "Last 100 operations show suspicious pattern!\n");
                fprintf(logfile, "Recent operations:\n");

                int start = behavior_window.count > 10 ? behavior_window.count - 10 : 0;
                for (int i = start; i < behavior_window.count; i++) {
                    fprintf(logfile, "  [%d] %s %s (size:%zu)\n",
                           i, behavior_window.records[i].operation,
                           behavior_window.records[i].path,
                           behavior_window.records[i].size);
                }
                fflush(logfile);
            }
            pthread_mutex_unlock(&log_lock);

            LOG_DEBUG("!!! BEHAVIOR ENTROPY THRESHOLD EXCEEDED !!!");
            LOG_DEBUG("!!! Entropy: %.6f > %.6f", entropy, BEHAVIOR_ENTROPY_THRESHOLD);

            // 복구 트리거 (내부에서 kill_red_team_processes 호출)
            trigger_restore();
        }

        // 윈도우 슬라이드: 뒤쪽 50개만 남기고 앞쪽 50개는 버림
        memmove(&behavior_window.records[0],
                &behavior_window.records[BEHAVIOR_WINDOW_SIZE/2],
                sizeof(OperationRecord) * (BEHAVIOR_WINDOW_SIZE/2));
        behavior_window.count = BEHAVIOR_WINDOW_SIZE / 2;
    }

    // 새 operation 레코드 추가
    OperationRecord *rec = &behavior_window.records[behavior_window.count];
    strncpy(rec->operation, operation, sizeof(rec->operation) - 1);
    rec->operation[sizeof(rec->operation) - 1] = '\0';
    strncpy(rec->path, path, sizeof(rec->path) - 1);
    rec->path[sizeof(rec->path) - 1] = '\0';

    // 현재 시간 기록 (초 + 마이크로초)
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    rec->timestamp = ts.tv_sec;
    rec->timestamp_usec = ts.tv_nsec / 1000;
    rec->size = size;

    behavior_window.count++;

    pthread_mutex_unlock(&behavior_window.lock);
}

// FUSE 콜백 ==========================================================================================================

// getattr
static int myfs_getattr(const char *path, struct stat *stbuf, struct fuse_file_info *fi) {
    (void) fi;

    struct fuse_context *ctx = fuse_get_context();
    pid_t pid = ctx ? ctx->pid : -1;

    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[GETATTR] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        return -EPERM;
    }

    // 미끼 파일의 속성값 설정
    if (is_fishing(relpath)){
        memset(stbuf, 0 ,sizeof(struct stat));
        stbuf->st_mode = S_IFREG | 0664; // 일반파일, rw-rw-r-- 권한
        stbuf->st_nlink = 1; // 하드링크의 수
        stbuf->st_uid = getuid(); // 소유자
        stbuf->st_gid = getgid(); // 소유자 그룹
        stbuf->st_atime = fake_time; // 접근 시간
        stbuf->st_mtime = fake_time; // 수정 시간
        stbuf->st_ctime = fake_time; // 변경 시간
        stbuf->st_blksize = 4096; // I/O 블록 사이즈

        if (strcmp(relpath, "test_0.txt") == 0) {
            stbuf->st_ino = 100; // I-Node
            stbuf->st_size = 4096; // 파일 크기
            stbuf->st_blocks = 8; // 할당된 512바이트 블록 수
        } else if (strcmp(relpath, "test_01.docx") == 0) {
            stbuf->st_ino = 101; // I-Node
            stbuf->st_size = 8192; // 파일 크기
            stbuf->st_blocks = 16; // 할당된 512바이트 블록 수
        } else if (strcmp(relpath, "test_990.c") == 0) {
            stbuf->st_ino = 200; // I-Node
            stbuf->st_size = 2048; // 파일 크기
            stbuf->st_blocks = 4; // 할당된 512바이트 블록 수
        } else {
            stbuf->st_ino = 201; // I-Node
            stbuf->st_size = 24576; // 파일 크기
            stbuf->st_blocks = 48; // 할당된 512바이트 블록 수
        }

        return 0;
    }

    int res = fstatat(base_fd, relpath, stbuf, AT_SYMLINK_NOFOLLOW);
    if (res == -1) return -errno;

    return 0;
}

// readdir
static int myfs_readdir(const char *path, void *buf, fuse_fill_dir_t filler,
                       off_t offset, struct fuse_file_info *fi,
                       enum fuse_readdir_flags flags) {
    struct fuse_context *ctx = fuse_get_context();
    pid_t pid = ctx ? ctx->pid : -1;

    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[READDIR] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        return -EPERM;
    }

    DIR *dp;
    struct dirent *de;
    int fd;

    (void) fi;
    (void) flags;

    fd = openat(base_fd, relpath, O_RDONLY | O_DIRECTORY);
    if (fd == -1) return -errno;

    dp = fdopendir(fd);
    if (dp == NULL) {
        close(fd);
        return -errno;
    }

    // 전체 리스트를 순회하기 위한 논리적 인덱스
    off_t current_index = 0;

    // 상단 미끼 파일 2개 추가(test_0.txt, test_01.docx)
    // 파일 별로 getattr에서 사용했던 미끼 파일의 속성값 그대로 이용
    const char *top_names[] = { "test_0.txt", "test_01.docx" }; // 상단 미끼 파일명
    off_t top_sizes[] = { 4096, 8192 };
    blkcnt_t top_blocks[] = { 8, 16 };
    int top_count = 2;

    for (int i = 0; i < top_count; i++) {
        // 현재 인덱스가 FUSE가 요청한 offset 이상일 때만 filler에 추가
        // 이미 커널에 전송해줬던 파일들은 건너뜀
        if (current_index >= offset) {
            struct stat st;
            memset(&st, 0, sizeof(st));
            st.st_ino = 100 + i;
            st.st_mode = S_IFREG | 0664;
            st.st_nlink = 1;
            st.st_uid = getuid();
            st.st_gid = getgid();
            st.st_atime = fake_time;
            st.st_mtime = fake_time;
            st.st_ctime = fake_time;
            st.st_size = top_sizes[i];
            st.st_blocks = top_blocks[i];

            // 다음 오프셋은 current_index + 1
            if (filler(buf, top_names[i], &st, current_index + 1, 0)) {
                closedir(dp);
                return 0; // 버퍼가 가득 차서 중단
            }
        }
        current_index++;  // 인덱스 증가
    }

    // 실제 파일들 추가
    while ((de = readdir(dp)) != NULL) {
        // 현재 인덱스가 FUSE가 요청한 offset 이상일 때만 filler에 추가
        // 이미 커널에 전송해줬던 파일들은 건너뜀
        if (current_index >= offset) {
            struct stat st;
            memset(&st, 0, sizeof(st));
            st.st_ino = de->d_ino;
            st.st_mode = de->d_type << 12;

            // 실제 파일의 d_off가 아니라, 우리의 논리적 인덱스를 사용
            if (filler(buf, de->d_name, &st, current_index + 1, 0)) {
                closedir(dp);
                return 0; // 버퍼가 가득 차서 중단
            }
        }
        current_index++;
    }

    // 하단 미끼 파일 2개 추가(test_990.c, test_991.hwp)
    // 파일 별로 getattr에서 사용했던 미끼 파일의 속성값 그대로 이용
    const char *bot_names[] = { "test_990.c", "test_991.hwp" };
    off_t bot_sizes[] = { 2048, 24576 };
    blkcnt_t bot_blocks[] = { 4, 48 };
    int bot_count = 2;

    for (int i = 0; i < bot_count; i++) {
        // 현재 인덱스가 FUSE가 요청한 offset 이상일 때만 filler에 추가
        // 이미 커널에 전송해줬던 파일들은 건너뜀
        if (current_index >= offset) {
            struct stat st;
            memset(&st, 0, sizeof(st));
            st.st_ino = 200 + i;
            st.st_mode = S_IFREG | 0664;
            st.st_nlink = 1;
            st.st_uid = getuid();
            st.st_gid = getgid();
            st.st_atime = fake_time;
            st.st_mtime = fake_time;
            st.st_ctime = fake_time;
            st.st_size = bot_sizes[i];
            st.st_blocks = bot_blocks[i];

            if (filler(buf, bot_names[i], &st, current_index + 1, 0)) {
                closedir(dp);
                return 0; // 버퍼가 가득 차서 중단
            }
        }
        current_index++;
    }

    closedir(dp);
    return 0;
}

// open
static int myfs_open(const char *path, struct fuse_file_info *fi) {
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    struct fuse_context *ctx = fuse_get_context(); // 현재 FUSE 호출 컨텍스트 얻기
    pid_t pid = ctx ? ctx->pid : -1; // 호출한 프로세스의 PID

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[OPEN] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        return -EPERM;
    }

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process){
        record_operation("open", path, 0); // 행위 기록
    

        // 심볼/문자열 검사
        if (pid > 0 && is_malicious_by_symbol(pid)) {  // PID 기반 심볼/문자열 검사
            handle_detection(pid);  // 악성 프로세스 대응 (PID/실행파일경로 블랙리스트 등록)
            return -EPERM;  // open 호출 차단
        }


        // 미끼파일 검사
        if (is_fishing(relpath)){
            fprintf(stderr, "[OPEN] {FISHING} Fishing detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }

        // 빈도 기반 탐지
        if ((fi->flags & (O_WRONLY | O_RDWR))) {
            if (check_frequency_limit(pid)) {
                fprintf(stderr, "[OPEN] {FREQUENCY} High frequency detected! (Child PID: %d)\n", pid);
                handle_detection(pid);
                return -EPERM;
            }
        }
    }

    res = openat(base_fd, relpath, fi->flags);
    if (res == -1)
        return -errno;

    fi->fh = (uint64_t)res;
    return 0;
}

// create
static int myfs_create(const char *path, mode_t mode, struct fuse_file_info *fi) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[CREATE] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        return -EPERM;
    }

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }
    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process){
        // 행위 기록
        record_operation("create", path, 0);



        // 미끼파일 검사
        if (is_fishing(relpath)){
            fprintf(stderr, "[CREATE] {FISHING} Fishing detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }

        // 빈도 기반 탐지
        if ((fi->flags & (O_WRONLY | O_RDWR))) {
            if (check_frequency_limit(pid)) {
                fprintf(stderr, "[CREATE] {FREQUENCY} High frequency detected! (Child PID: %d)\n", pid);
                handle_detection(pid);
                return -EPERM;
            }
        }
    }

    res = openat(base_fd, relpath, fi->flags | O_CREAT, mode);
    if (res == -1)
        return -errno;

    fi->fh = (uint64_t)res;
    return 0;
}

// read
static int myfs_read(const char *path, char *buf, size_t size, off_t offset,
                    struct fuse_file_info *fi) {
    (void) path;

    struct fuse_context *ctx = fuse_get_context();
    pid_t pid = ctx ? ctx->pid : -1;

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단 및 복구 작업 수행
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[READ] Blocked by blacklist: pid=%d\n", pid);
        trigger_restore();
        return -EPERM;
    }

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("read", path, size);
    }

    int res = pread((int)fi->fh, buf, size, offset);
    if (res == -1)
        return -errno;

    return res;
}

// write
static int myfs_write(const char *path, const char *buf, size_t size,
                     off_t offset, struct fuse_file_info *fi) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID

    // 복구 중인지 확인
    pthread_mutex_lock(&restore_lock);
    int is_restoring = restore_in_progress;
    pthread_mutex_unlock(&restore_lock);

    if (is_restoring) {
        LOG_DEBUG("[myfs_write] Write blocked - restore in progress: %s", path);
        return -EBUSY;
    }

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[WRITE] Blocked by blacklist: pid=%d, offset=%ld, size=%zu\n",
                pid, (long)offset, size);
        return -EPERM;
    }

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("write", path, size);



        // 파일 엔트로피 검사
        write_counter++;
        if (write_counter % ENTROPY_SAMPLE_RATE == 0) {
            float file_entropy = calculate_file_entropy(buf, size);
            update_file_entropy_log(path, file_entropy);

            if (file_entropy >= FILE_ENTROPY_THRESHOLD) {
                pthread_mutex_lock(&log_lock);
                if (logfile) {
                    fprintf(logfile, "!!! BLOCKED: High file entropy %.6f on file: %s\n",
                        file_entropy, path);
                    fflush(logfile);
                }
                pthread_mutex_unlock(&log_lock);

                LOG_DEBUG("!!! HIGH FILE ENTROPY DETECTED: %.6f, path: %s",
                        file_entropy, path);

                if (pid > 0) {
                    handle_detection(pid);
                } else {
                    trigger_restore();
                }

                return -EACCES;
            }
        }

        // 매직넘버
        // 보호 대상 확장자 + 헤더(앞 8바이트) 덮기 시도일 때만 탐지
        if (pid > 0 &&
            is_protected_file(path) &&
            is_magic_area_overwrite(fi->fh, offset, size)) {

            fprintf(stderr,
                    "[WRITE] {MAGIC} Magic number overwrite detected: "
                    "pid=%d, path=%s, offset=%ld, size=%zu\n",
                    pid, path, (long)offset, size);

            handle_detection(pid);
            return -EPERM;
        }
    }
    int res = pwrite((int)fi->fh, buf, size, offset);
    if (res == -1)
        return -errno;

    return res;
}

// release
static int myfs_release(const char *path, struct fuse_file_info *fi) {
    (void) path;  // path 사용 안 함
    close((int)fi->fh);
    return 0;
}

// unlink
static int myfs_unlink(const char *path) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[UNLINK] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        trigger_restore();
        return -EPERM;
    }

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("unlink", path, 0);

        // 미끼파일 검사
        if (is_fishing(relpath)) {
            fprintf(stderr, "[UNLINK] {FISHING} Fishing detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }

        // 빈도 기반 탐지
        if (check_frequency_limit(pid)) {
            fprintf(stderr, "[UNLINK] {FREQUENCY} High frequency detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }
    }

    res = unlinkat(base_fd, relpath, 0);
    if (res == -1)
        return -errno;

    return 0;
}

// mkdir
static int myfs_mkdir(const char *path, mode_t mode) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("mkdir", path, 0);
    }
    res = mkdirat(base_fd, relpath, mode);
    if (res == -1)
        return -errno;

    return 0;
}

// rmdir
static int myfs_rmdir(const char *path) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("rmdir", path, 0);
    }
    res = unlinkat(base_fd, relpath, AT_REMOVEDIR);
    if (res == -1)
        return -errno;

    return 0;
}

// rename
static int myfs_rename(const char *from, const char *to, unsigned int flags) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relfrom[PATH_MAX];
    char relto[PATH_MAX];
    get_relative_path(from, relfrom);
    get_relative_path(to, relto);

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[RENAME] Blocked by blacklist: pid=%d on %s -> %s\n",
                pid, relfrom, relto);
        return -EPERM;
    }

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 행위 기록
        record_operation("rename", from, 0);

        // 미끼파일 검사
        if (is_fishing(relfrom) || is_fishing(relto)){
            fprintf(stderr, "[RENAME] {FISHING} Fishing detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }

        // 빈도 기반 탐지
        if (check_frequency_limit(pid)) {
            fprintf(stderr, "[RENAME] {FREQUENCY} High frequency detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }
    }
    if (flags)
        return -EINVAL;

    res = renameat(base_fd, relfrom, base_fd, relto);
    if (res == -1)
        return -errno;

    return 0;
}

// utimens
static int myfs_utimens(const char *path, const struct timespec tv[2],
                       struct fuse_file_info *fi) {
    struct fuse_context *ctx = fuse_get_context();  // FUSE 컨텍스트
    pid_t pid = ctx ? ctx->pid : -1;  // 호출 프로세스 PID
    int res;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,
                "[UTIMENS] Blocked by blacklist: pid=%d on %s\n",
                pid, relpath);
        return -EPERM;
    }

    int is_safe_process = 0; // 프로세스가 안전한지 아닌지 저장할 변수
    char exec_path[PATH_MAX];

    // PID가 유효하면 경로를 구해오고, 화이트리스트에 있는지 확인
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }

    // 안전하지 않은 프로세스인 경우에만
    if (!is_safe_process) {
        // 미끼파일
        if (is_fishing(relpath)){
            fprintf(stderr, "[UTIMENS] {FISHING} Fishing detected! (Child PID: %d)\n", pid);
            handle_detection(pid);
            return -EPERM;
        }
    }
    if (fi != NULL && fi->fh != 0) {
        res = futimens((int)fi->fh, tv);
    } else {
        res = utimensat(base_fd, relpath, tv, 0);
    }

    if (res == -1)
        return -errno;

    return 0;
}

// FUSE 초기화 및 종료 --------------------------------------------------------------------------------------------------

void *myfs_init(struct fuse_conn_info *conn, struct fuse_config *cfg) {
    (void)conn;
    cfg->use_ino = 1;

    memset(&behavior_window, 0, sizeof(BehaviorWindow));
    pthread_mutex_init(&behavior_window.lock, NULL);

    logfile = fopen(log_file_path, "a");
    if (logfile) {
        fprintf(logfile, "==========================================\n");
        fprintf(logfile, "FUSE Monitoring Started v2.0\n");
        fprintf(logfile, "File Entropy Threshold: %.2f\n", FILE_ENTROPY_THRESHOLD);
        fprintf(logfile, "Behavior Entropy Threshold: %.2f\n", BEHAVIOR_ENTROPY_THRESHOLD);
        fprintf(logfile, "Behavior Window Size: %d operations\n", BEHAVIOR_WINDOW_SIZE);
        fprintf(logfile, "Red Team Process Kill: ENABLED\n");
        fprintf(logfile, "==========================================\n");
        fflush(logfile);
    }

    pthread_mutex_init(&restore_lock, NULL);
    pthread_mutex_init(&log_lock, NULL);

    return NULL;
}

void myfs_destroy(void *private_data) {
    (void)private_data;

    pthread_mutex_lock(&log_lock);
    if (logfile) {
        fprintf(logfile, "FUSE Stopped\n");
        fclose(logfile);
        logfile = NULL;
    }
    pthread_mutex_unlock(&log_lock);

    pthread_mutex_destroy(&restore_lock);
    pthread_mutex_destroy(&log_lock);
    pthread_mutex_destroy(&behavior_window.lock);
}

// FUSE truncate(파일 크기 변경) 방어 --------------------------------------------------------------------------------------------------

// 트랜케이트 행위 모니터링용 정보 구조체
typedef struct {
    time_t last_time;
    int count;
} TruncateRecord;

#define MAX_TRUNCATE_TRACKS 1024
static TruncateRecord truncate_records[MAX_TRUNCATE_TRACKS];
static char truncate_paths[MAX_TRUNCATE_TRACKS][PATH_MAX];

// 트랜케이트 행위 기록 (경로 기준)
static TruncateRecord* get_truncate_record(const char *path) {
    for (int i = 0; i < MAX_TRUNCATE_TRACKS; i++) {
        if (truncate_paths[i][0] != '\0' && strcmp(truncate_paths[i], path) == 0)
            return &truncate_records[i];
        if (truncate_paths[i][0] == '\0') {
            // strncpy 대신 snprintf 사용으로 경고 제거
            snprintf(truncate_paths[i], PATH_MAX, "%s", path);
            truncate_records[i].count = 0;
            truncate_records[i].last_time = time(NULL);
            return &truncate_records[i];
        }
    }
    return NULL;
}

// 랜섬웨어 의심 truncate 패턴 (5초 이내 3회 이상)
static int is_suspicious_truncate(const char *path) {
    TruncateRecord *rec = get_truncate_record(path);
    if (!rec) return 0;
    time_t now = time(NULL);
    if (now - rec->last_time > 5) { // 5초 초과시 초기화
        rec->count = 1;
        rec->last_time = now;
        return 0;
    }
    rec->last_time = now;
    rec->count++;
    if (rec->count >= 3) {
        rec->count = 0; // 방어 후 초기화
        return 1;
    }
    return 0;
}

// 랜섬웨어 truncate 방어
static int myfs_truncate(const char *path, off_t size, struct fuse_file_info *fi) {
    struct fuse_context *ctx = fuse_get_context();
    pid_t pid = ctx ? ctx->pid : -1;
    char relpath[PATH_MAX];
    get_relative_path(path, relpath);

    int is_safe_process = 0;
    char exec_path[PATH_MAX];

    // 이미 블랙리스트에 등록된 PID 및 실행 파일은 즉시 차단
    if (pid > 0 && is_blocked(pid)) {
        fprintf(stderr,"[TRUNCATE] Blocked by blacklist: pid=%d on %s\n",pid, relpath);
        return -EPERM;
    }
    // 화이트리스트 처리
    if (pid > 0 && get_executable_path(pid, exec_path, sizeof(exec_path))) {
        if (is_in_whitelist(exec_path)) {
            is_safe_process = 1;
        }
    }
    // 안전하지 않은 프로세스만 행위 기록
    if (!is_safe_process) {
        record_operation("truncate", path, (size_t)size); // 기존 포맷 유지

        // 랜섬웨어 의심 패턴 탐지: 5초내 3회 이상 truncate 요청
        if (is_suspicious_truncate(relpath)) {
            fprintf(stderr,"[TRUNCATE] {SUSPICIOUS} Frequent truncate detected: pid=%d, path=%s\n",pid, relpath);
            handle_detection(pid);
            return -EPERM;
        }
    }

    // 실제 truncate 호출
    int res;
    if (fi && fi->fh > 0)
        res = ftruncate((int)fi->fh, size);
    else
        res = truncate(relpath, size);
    if (res == -1)
        return -errno;
    return 0;
}

// 파일시스템 연산자 구조체 ---------------------------------------------------------------------------------------------

static const struct fuse_operations myfs_oper = {
    .init       = myfs_init,
    .destroy    = myfs_destroy,
    .getattr    = myfs_getattr,
    .readdir    = myfs_readdir,
    .open       = myfs_open,
    .create     = myfs_create,
    .read       = myfs_read,
    .write      = myfs_write,
    .release    = myfs_release,
    .unlink     = myfs_unlink,
    .mkdir      = myfs_mkdir,
    .rmdir      = myfs_rmdir,
    .rename     = myfs_rename,
    .utimens    = myfs_utimens,
    .truncate   = myfs_truncate,
};

// 경로 설정 함수 -------------------------------------------------------------------------------------------------------

static void set_backend_path(const char *input_path) {
    char cwd[PATH_MAX];
    if (getcwd(cwd, sizeof(cwd)) == NULL) {
        exit(EXIT_FAILURE);
    }

    if (realpath(input_path, backend_dir_path) == NULL) {
        exit(EXIT_FAILURE);
    }

    size_t cwd_len = strlen(cwd);
    if (cwd_len + 21 > sizeof(log_file_path)) {
        exit(EXIT_FAILURE);
    }

    snprintf(log_file_path, sizeof(log_file_path), "%s/fuse_operations.log", cwd);

    if (cwd_len + 23 > sizeof(file_entropy_log_path)) {
        exit(EXIT_FAILURE);
    }

    snprintf(file_entropy_log_path, sizeof(file_entropy_log_path),
             "%s/file_entropy_log.txt", cwd);

    if (cwd_len + 27 > sizeof(behavior_entropy_log_path)) {
        exit(EXIT_FAILURE);
    }

    snprintf(behavior_entropy_log_path, sizeof(behavior_entropy_log_path),
             "%s/behavior_entropy_log.txt", cwd);
}

// main 함수 -----------------------------------------------------------------------------------------------------------

int main(int argc, char *argv[]) {
    struct fuse_args args = FUSE_ARGS_INIT(0, NULL);

    fake_time = time(NULL) - 3600; // 1시간 전으로 미끼 파일 시간 설정

    // FUSE 프로세스의 PID 및 PGID 저장
    g_fuse_pid = getpid();
    g_fuse_pgid = getpgrp();

    // 프로그램 이름 추가
    if (fuse_opt_add_arg(&args, argv[0]) == -1) {
        fprintf(stderr, "Failed to add program name to fuse args\n");
        return -1;
    }

    // "-f" 옵션 추가하여 포그라운드 모드로 실행
    if (fuse_opt_add_arg(&args, "-f") == -1) {
        fprintf(stderr, "Failed to add '-f' option to fuse args\n");
        return -1;
    }

    // 기존 인자들을 추가
    for (int i = 1; i < argc; i++) {
        if (fuse_opt_add_arg(&args, argv[i]) == -1) {
            fprintf(stderr, "Failed to add argument '%s' to fuse args\n", argv[i]);
            return -1;
        }
    }

    if (args.argc < 2) {
        fprintf(stderr, "Usage: %s <mountpoint>\n", argv[0]);
        fuse_opt_free_args(&args);
        return -1;
    }

    // 마운트 포인트 경로를 저장
    char *mountpoint = realpath(args.argv[args.argc - 1], NULL);
    if (mountpoint == NULL) {
        perror("realpath");
        fuse_opt_free_args(&args);
        return -1;
    }

    // 백엔드 경로 설정
    set_backend_path(mountpoint);

    printf("===========================================\n");
    printf("FUSE v2.0 - Ransomware Defense System\n");
    printf("===========================================\n");
    printf("Backend Directory: %s\n", backend_dir_path);
    printf("File Entropy Threshold: %.2f\n", FILE_ENTROPY_THRESHOLD);
    printf("Behavior Entropy Threshold: %.2f\n", BEHAVIOR_ENTROPY_THRESHOLD);
    printf("Red Team Process Kill: ENABLED\n");
    printf("File Entropy Log: %s\n", file_entropy_log_path);
    printf("Behavior Entropy Log: %s\n", behavior_entropy_log_path);
    printf("===========================================\n");

    // 백업 초기화
    if (initialize_target_backup(mountpoint) != 0) {
        free(mountpoint);
        return 1;
    }

    // 마운트하기 전에 마운트 포인트 디렉터리를 엽니다.
    base_fd = open(mountpoint, O_RDONLY | O_DIRECTORY);
    if (base_fd == -1) {
        perror("open");
        free(mountpoint);
        fuse_opt_free_args(&args);
        return -1;
    }

    free(mountpoint);

    // FUSE 파일시스템 실행
    int ret = fuse_main(args.argc, args.argv, &myfs_oper, NULL);

    fuse_opt_free_args(&args);
    close(base_fd);
    return ret;
}