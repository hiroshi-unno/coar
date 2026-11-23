# Tests the self-contained zip file submitted to SV-COMP.
# SV-COMP 2027 runs on Ubuntu 26.04 LTS.
FROM ubuntu:26.04

RUN apt update \
 && apt install -y \
        unzip

# The archive's required Ubuntu packages (FM-Tools entry): gcc and libc6-dev for the new Ptr2Arr's
# preprocessing.  Ubuntu 26.04 has no clang-14.
# Without `--no-install-recommends`, apt installs `libz3-4` and coar will not run correctly.
RUN  apt install -y --no-install-recommends gcc libc6-dev python3 python3-yaml

RUN apt clean \
&& rm -rf /var/lib/apt/lists/*

WORKDIR /root
COPY --chmod=755 ./script/svcomp/coar.zip .
RUN unzip coar

WORKDIR /root/coar

# ENTRYPOINT [ "/root/coar/smoketest.sh" ]