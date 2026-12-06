#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stddef.h>
#include <sys/mman.h>

static int use_read_fallback(size_t length, int flags, int fd) {
    return fd >= 0 && length <= 65536 && (flags & MAP_FIXED_NOREPLACE) != 0;
}

void *mmap(void *address, size_t length, int prot, int flags, int fd, off_t offset) {
    if (use_read_fallback(length, flags, fd)) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    void *(*system_mmap)(void *, size_t, int, int, int, off_t) = dlsym(RTLD_NEXT, "mmap");
    return system_mmap(address, length, prot, flags, fd, offset);
}

void *mmap64(void *address, size_t length, int prot, int flags, int fd, off_t offset) {
    if (use_read_fallback(length, flags, fd)) {
        errno = ENOMEM;
        return MAP_FAILED;
    }
    void *(*system_mmap64)(void *, size_t, int, int, int, off_t) = dlsym(RTLD_NEXT, "mmap64");
    return system_mmap64(address, length, prot, flags, fd, offset);
}
