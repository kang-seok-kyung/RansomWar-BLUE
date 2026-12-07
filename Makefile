CC = gcc
TARGET = blue5
OBJS = blue5.o

CFLAGS = -Wall -Wextra -O2 $(shell pkg-config fuse3 --cflags)

LDFLAGS = $(shell pkg-config fuse3 --libs) -lm -pthread

all: $(TARGET)

$(TARGET): $(OBJS)
	$(CC) -o $@ $^ $(LDFLAGS)

.c.o:
	$(CC) $(CFLAGS) -c -o $@ $<

clean:
	rm -f $(OBJS) $(TARGET) fuse_operations.log
