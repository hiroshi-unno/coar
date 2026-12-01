# The clang 19 that script/gen_ll_from_c.sh compiles the C reproducers with, pinned so that its output is the same
# bytes on every machine: Ubuntu 24.04 by digest, and clang-19 with the i386 C library headers from Ubuntu's snapshot
# archive at a fixed date (ca-certificates first, from the image's own archive, because the snapshot service is https).
# Gives Ubuntu clang 19.1.1 (1:19.1.1-1ubuntu1~24.04.2) and libc6-dev / libc6-dev-i386 2.39-0ubuntu8.12.  The build
# takes about 18 minutes (the snapshot archive is slow) and the image is about 520 MB.
FROM ubuntu:24.04@sha256:562111b88caa79c71391c0c4d3c2114a7d5c35915c20561fd893cb1e07929e6b
ARG SNAP=20261120T000000Z
RUN apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq --no-install-recommends ca-certificates && \
    apt-get update -qq --snapshot $SNAP && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq --no-install-recommends --snapshot $SNAP clang-19 libc6-dev-i386 && \
    rm -rf /var/lib/apt/lists/* && clang-19 --version && dpkg-query -W clang-19 libc6-dev-i386 libc6-dev
