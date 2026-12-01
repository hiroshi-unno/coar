# Dockerfile for SV-COMP 2026
# Verification targets: Termination, Memory-Safety
# - coar (with its direct LLVM frontend), its-conversion, llvm2kittel, and llvm2lts (with clang 19.1.7) available
# - The `solver` command can be used to invoke MuVal for verification

# - In the referenced `artifacts/cav21ae_dt/Dockerfile`, llvm-3.6.2 was built from source code, but using a prebuilt binary also seems to be fine.

# ---- llvm2kittel dependencies (rarely change) ----
FROM ubuntu:18.04 AS llvm2kittel-dependencies

# Install dependencies for llvm and llvm2kittel
RUN apt update && apt install -y \
        build-essential \
        git \
        wget \
        xz-utils \
        gcc-4.8 \
        g++-4.8 \
        cmake \
        libgmp-dev

WORKDIR /root

# Download and extract prebuilt-binary of llvm-3.6.2
RUN mkdir -p /root/llvm-3.6.2 && \
    wget -O - https://releases.llvm.org/3.6.2/clang+llvm-3.6.2-x86_64-linux-gnu-ubuntu-15.04.tar.xz \
    | tar Jxf - --strip-components=1 -C /root/llvm-3.6.2
ENV PATH="/root/llvm-3.6.2/bin:$PATH"

# ---- llvm2kittel builder (frequently change) ----
FROM llvm2kittel-dependencies AS llvm2kittel-builder

COPY script/llvm2kittel_route/llvm2kittel /root/llvm2kittel
WORKDIR /root/llvm2kittel/build
RUN CC=gcc-4.8 CXX=g++-4.8 cmake -DCMAKE_PREFIX_PATH=/root/llvm-3.6.2.src/build .. && \
    make -j $(nproc)

# ---- Ptr2Arr dependencies (rarely change) ----
FROM ubuntu:22.04 AS ptr2arr-dependencies
RUN apt-get update && apt-get install -y \
    build-essential git wget \
    zlib1g-dev libffi-dev libxml2-dev libedit-dev \
    libclang-14-dev clang-14 llvm-14-dev

RUN wget https://github.com/Kitware/CMake/releases/download/v3.27.8/cmake-3.27.8-linux-x86_64.tar.gz \
 && tar -xzf cmake-3.27.8-linux-x86_64.tar.gz -C /opt \
 && ln -s /opt/cmake-3.27.8-linux-x86_64/bin/cmake /usr/local/bin/cmake

# Clone and build dg repository
WORKDIR /root
RUN git clone https://github.com/mchalupa/dg
WORKDIR /root/dg
RUN mkdir build
WORKDIR /root/dg/build
RUN cmake .. && make -j $(nproc)

# ---- Ptr2Arr builder (frequently change) ----
FROM ptr2arr-dependencies AS ptr2arr-builder

# Copy and build Ptr2Arr
WORKDIR /root
COPY script/llvm2kittel_route/Ptr2Arr /root/Ptr2Arr
RUN cd /root/Ptr2Arr \
 && rm -rf build && mkdir build && cd build \
    && CLANG_RESOURCE_DIR=$(clang-14 -print-resource-dir) && \
       cmake .. -DCMAKE_C_COMPILER=clang-14 -DCMAKE_CXX_COMPILER=clang++-14 \
       -DCMAKE_CXX_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       -DCMAKE_C_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       && make -j $(nproc)

# Copy and build SemanticAugmentor
WORKDIR /root
COPY script/llvm2kittel_route/SemanticAugmentor /root/SemanticAugmentor
RUN cd /root/SemanticAugmentor \
 && rm -rf build && mkdir build && cd build \
    && CLANG_RESOURCE_DIR=$(clang-14 -print-resource-dir) && \
       cmake .. -DCMAKE_C_COMPILER=clang-14 -DCMAKE_CXX_COMPILER=clang++-14 \
       -DCMAKE_CXX_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       -DCMAKE_C_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       && make -j $(nproc)

# Copy and build TypeAnnotator
WORKDIR /root
COPY script/llvm2kittel_route/TypeAnnotator /root/TypeAnnotator
RUN cd /root/TypeAnnotator \
 && rm -rf build && mkdir build && cd build \
    && CLANG_RESOURCE_DIR=$(clang-14 -print-resource-dir) && \
       cmake .. -DCMAKE_C_COMPILER=clang-14 -DCMAKE_CXX_COMPILER=clang++-14 \
       -DCMAKE_CXX_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       -DCMAKE_C_FLAGS="-I${CLANG_RESOURCE_DIR}/include" \
       && make -j $(nproc)

# ---- LLVM 19.1.7 release (rarely change) ----
# The official prebuilt release, unpacked as LLVM 3.6.2 is above: its clang-19
# compiles the input C to LLVM IR for llvm2lts, and its static libraries (LLVM
# bitcode, built for ThinLTO, so they are linked with an lld of 19.1.7) are what
# llvm2lts and CoAR link.
FROM ubuntu:25.10 AS llvm19-release
RUN apt-get update && apt-get install -y curl xz-utils ca-certificates
ARG LLVM19_SHA256=4a5ec53951a584ed36f80240f6fbf8fdd46b4cf6c7ee87cc2d5018dc37caf679
RUN curl -fsSL -o /tmp/llvm.tar.xz \
      https://github.com/llvm/llvm-project/releases/download/llvmorg-19.1.7/LLVM-19.1.7-Linux-X64.tar.xz \
 && echo "${LLVM19_SHA256}  /tmp/llvm.tar.xz" | sha256sum -c - \
 && mkdir -p /opt/llvm-19.1.7 \
 && tar xJf /tmp/llvm.tar.xz --strip-components=1 -C /opt/llvm-19.1.7 \
 && rm /tmp/llvm.tar.xz

# ---- llvm2lts builder (frequently change) ----
FROM ocaml/opam:ubuntu-25.10-ocaml-5.4 AS llvm2lts-builder
USER opam:opam
# The bindings' cmake configuration requires a Python 3 interpreter, which the
# base image does not always carry (its build of 2026-10-15 did not).
RUN sudo apt-get update && sudo apt-get install -y \
        cmake libffi-dev libxml2-dev libzstd-dev lld-19 pkg-config python3 zlib1g-dev \
 && sudo rm -rf /var/lib/apt/lists/*
RUN sudo ln -f /usr/bin/opam-2.3 /usr/bin/opam
COPY --from=llvm19-release /opt/llvm-19.1.7/bin/llvm-config /opt/llvm-19.1.7/bin/
COPY --from=llvm19-release /opt/llvm-19.1.7/include /opt/llvm-19.1.7/include
COPY --from=llvm19-release /opt/llvm-19.1.7/lib /opt/llvm-19.1.7/lib
# The release's lld is linked against libxml2.so.2, which Ubuntu 25.10 no longer
# ships (it has libxml2.so.16), so it cannot start there; Ubuntu's lld-19 is the
# same LLVM version, 19.1.7, and reads the release's ThinLTO bitcode.
RUN sudo ln -s /usr/lib/llvm-19/bin/ld.lld /opt/llvm-19.1.7/bin/ld.lld \
 && sudo ln -s /opt/llvm-19.1.7/bin/llvm-config /usr/local/bin/llvm-config-19
ENV OPAMJOBS=2
WORKDIR /home/opam/llvm2lts
# The LLVM above is not a system package, so the depext check is skipped for
# the bindings (conf-llvm-static finds it through llvm-config-19).
RUN opam update && opam install --no-depexts llvm.19-static
# llvm2lts is a library of the CoAR project sharing lib/llvmBind with the direct
# frontend: the project's files and those two directories are all the
# executable needs (dune builds only what bin/main.exe depends on).
COPY --chown=opam:opam dune-project CoAR.opam /home/opam/llvm2lts/
COPY --chown=opam:opam lib/llvmBind /home/opam/llvm2lts/lib/llvmBind
COPY --chown=opam:opam lib/llvm2lts /home/opam/llvm2lts/lib/llvm2lts
RUN eval $(opam env) \
 && PATH="$PATH:/opt/llvm-19.1.7/bin" OCAMLPARAM="_,ccopt=-fuse-ld=lld" LLVM2LTS_BUILD=1 \
      dune build lib/llvm2lts/bin/main.exe

# ---- Ptr2ArrFC builder (the new Ptr2Arr, on Frama-C 33.0) ----
# Built on Ubuntu 24.04, whose glibc is the oldest of the systems the archive runs on (the FM-Tools
# CI's ubuntu:24.04; the competition's Ubuntu 26.04).  The executable links the Frama-C kernel
# statically; at run time it needs only Frama-C's share directory (machine descriptions, its libc),
# copied beside it, and clang 19 as the C preprocessor (the archive's, named by --clang).  The archive's
# coar links the same rewriting (coar-builder-2404); this executable is for solver_llvm2lts.sh, and the
# share directory serves both.
FROM ocaml/opam:ubuntu-24.04-ocaml-5.4 AS ptr2arrfc-builder
USER opam:opam
RUN sudo apt-get update && sudo apt-get install -y \
        autoconf graphviz libgmp-dev pkg-config zlib1g-dev \
 && sudo rm -rf /var/lib/apt/lists/*
RUN sudo ln -f /usr/bin/opam-2.3 /usr/bin/opam
ENV OPAMJOBS=2
RUN opam update && opam install -y frama-c.33.0
COPY --chown=opam:opam lib/Ptr2ArrFC /home/opam/Ptr2ArrFC
WORKDIR /home/opam/Ptr2ArrFC
RUN eval $(opam env) \
 && dune build --root . bin/ptr2arr.exe \
 && mkdir -p /home/opam/out \
 && cp _build/default/bin/ptr2arr.exe /home/opam/out/ptr2arr_fc \
 && cp -r "$(opam var share)/frama-c" /home/opam/out/frama-c-share \
 && cp "$(opam var doc)/frama-c/LICENSE" /home/opam/out/frama-c.license
# The witness composer of the direct frontend (lib/athenaWitness), built beside Ptr2ArrFC, whose
# record it reads.
RUN opam install -y yaml cmdliner
COPY --chown=opam:opam lib/athenaWitness /home/opam/Witness
RUN eval $(opam env) \
 && dune build --root /home/opam/Witness bin/main.exe \
 && cp /home/opam/Witness/_build/default/bin/main.exe /home/opam/out/athena-witness
# Frama-C's license texts (LGPL 2.1 and the licenses of the files it names): the LICENSE file
# installed with Frama-C only points to them, and the archive's ptr2arr_fc and coar link Frama-C statically.
RUN eval $(opam env) \
 && opam source frama-c.33.0 --dir /tmp/frama-c-src \
 && cp -r /tmp/frama-c-src/licenses /home/opam/out/frama-c-licenses \
 && rm -rf /tmp/frama-c-src

# ---- CoAR for the archive, built on Ubuntu 24.04, with the direct LLVM frontend ----
# coar:latest is built on Ubuntu 25.10, where glibc 2.42 gives the terminal functions OCaml's Unix
# library links (cfsetospeed and the like) new symbol versions, so that binary needs GLIBC_2.42 and
# does not start on Ubuntu 24.04 (glibc 2.39), the system of the FM-Tools CI's smoke test.  The
# archive's coar, and the libz3 and Apron libraries it is linked with, are built again here; only the
# files the build reads are copied (the repository's benchmarks are not).  The LLVM 19 OCaml
# bindings (llvm.19-static, against the release's static libraries) are installed too, so that the
# optional library lib/LLVMFront (-p llvm*) is built.  Those libraries are LLVM bitcode for ThinLTO,
# linked by the release's own lld: on Ubuntu 24.04 it starts (libxml2.so.2 is there), and its LLVM
# version is the bitcode's.  With them and Frama-C 33.0 (as in ptr2arrfc-builder), the sources of
# the rewriting (lib/Ptr2ArrFC) and of llvm2lts (lib/llvm2lts) give the optional libraries
# Athena needs, so that coar runs the whole C route itself (-p cterm/csafe under an Athena
# configuration, as helpers/solver.sh's --ptr2arr=fc does).
FROM ocaml/opam:ubuntu-24.04-ocaml-5.4 AS coar-builder-2404
USER opam:opam
RUN sudo apt update && sudo apt install -y \
        autoconf \
        cmake \
        graphviz \
        libblas-dev \
        libffi-dev \
        libglpk-dev \
        libgmp-dev \
        liblapack-dev \
        libmpfr-dev \
        libxml2-dev \
        libzstd-dev \
        pkg-config \
        python3 \
        zlib1g-dev \
 && sudo apt clean \
 && sudo rm -rf /var/lib/apt/lists/*
RUN sudo ln -f /usr/bin/opam-2.3 /usr/bin/opam
COPY --from=llvm19-release /opt/llvm-19.1.7/bin/llvm-config /opt/llvm-19.1.7/bin/
COPY --from=llvm19-release /opt/llvm-19.1.7/bin/lld /opt/llvm-19.1.7/bin/
COPY --from=llvm19-release /opt/llvm-19.1.7/include /opt/llvm-19.1.7/include
COPY --from=llvm19-release /opt/llvm-19.1.7/lib /opt/llvm-19.1.7/lib
RUN sudo ln -s lld /opt/llvm-19.1.7/bin/ld.lld \
 && sudo ln -s /opt/llvm-19.1.7/bin/llvm-config /usr/local/bin/llvm-config-19
COPY --chown=opam:opam ./CoAR.opam /home/opam/coar/CoAR.opam
WORKDIR /home/opam/coar
# The LLVM above is not a system package, so the depext check is skipped for
# the bindings (conf-llvm-static finds it through llvm-config-19).
RUN opam update \
 && opam install . --deps-only \
 && opam install --no-depexts llvm.19-static \
 && opam install -y frama-c.33.0
COPY --chown=opam:opam dune dune-project main.ml /home/opam/coar/
COPY --chown=opam:opam lib /home/opam/coar/lib
RUN eval $(opam env) \
 && PATH="$PATH:/opt/llvm-19.1.7/bin" OCAMLPARAM="_,ccopt=-fuse-ld=lld" dune build main.exe

# ---- cvc5 ----
# The static release build of cvc5, run as a process (./cvc5 or cvc5 on PATH) by the
# floating-point clause checker beside the in-process Z3; without it those questions are
# asked of Z3 alone.
FROM ubuntu:24.04 AS cvc5-release
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates unzip wget \
 && rm -rf /var/lib/apt/lists/*
RUN wget -q -O /tmp/cvc5.zip https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.2/cvc5-Linux-x86_64-static.zip \
 && unzip -q /tmp/cvc5.zip -d /tmp \
 && mkdir -p /out/licenses \
 && cp /tmp/cvc5-Linux-x86_64-static/bin/cvc5 /out/cvc5 \
 && cp /tmp/cvc5-Linux-x86_64-static/COPYING /out/cvc5.license \
 && cp -r /tmp/cvc5-Linux-x86_64-static/licenses/. /out/licenses/ \
 && /out/cvc5 --version | head -1

# ---- final runtime ----
FROM coar:latest AS final-stage

# Without `--no-install-recommends`, apt installs `libz3-4` and coar will not run correctly.
# gcc is a required Ubuntu package of the submission (fm-tools); libc6-dev and libc6-dev-i386 give
# clang 19 the headers it preprocesses and compiles a task with.
RUN apt-get update && apt-get install -y --no-install-recommends \
    clang-14 gcc libc6-dev libc6-dev-i386 python3 python3-yaml python3-pip ca-certificates wget zip

RUN apt clean \
&& rm -rf /var/lib/apt/lists/*

# When executed with apptainer exec --fakeroot, there is a risk that /root inside the container will be overwritten, so move the files under /root to /opt/coar.
RUN mkdir -p /opt/coar/bin
RUN mv /root/coar/main.exe /opt/coar/bin/coar
# The 24.04 build replaces it (see coar-builder-2404).
COPY --chmod=755 --from=coar-builder-2404 /home/opam/coar/_build/default/main.exe /opt/coar/bin/coar
RUN mkdir -p /opt/coar/config && mv /root/coar/config /opt/coar
RUN chmod a+rw /opt/coar

# Copy binaries of llvm-3.6.2 and llvm2kittel from builder
COPY --chmod=755 --from=llvm2kittel-builder /root/llvm-3.6.2/ /opt/coar/bin/llvm-3.6.2
COPY --chmod=755 --from=llvm2kittel-builder /root/llvm2kittel/build/llvm2kittel /opt/coar/bin/llvm2kittel

# Copy clang 19.1.7 (with its own headers, found relative to the binary) and
# llvm2lts.  libc6-dev-i386 gives clang the 32-bit headers that -m32 needs.
COPY --chmod=755 --from=llvm19-release /opt/llvm-19.1.7/bin/clang-19 /opt/coar/bin/llvm-19.1.7/bin/clang-19
COPY --from=llvm19-release /opt/llvm-19.1.7/lib/clang /opt/coar/bin/llvm-19.1.7/lib/clang
COPY --chmod=755 --from=llvm2lts-builder /home/opam/llvm2lts/_build/default/lib/llvm2lts/bin/main.exe /opt/coar/bin/llvm2lts

# Copy the new Ptr2Arr and Frama-C's share directory: helpers/solver.sh names the directory to coar as
# its Athena configuration's framac_share, helpers/solver_llvm2lts.sh to ptr2arr_fc through
# DUNE_DIR_LOCATIONS (frama-c:share:/opt/coar/share/frama-c).
COPY --chmod=755 --from=ptr2arrfc-builder /home/opam/out/ptr2arr_fc /opt/coar/bin/ptr2arr_fc
COPY --chmod=755 --from=ptr2arrfc-builder /home/opam/out/athena-witness /opt/coar/bin/athena-witness
COPY --from=ptr2arrfc-builder /home/opam/out/frama-c-share /opt/coar/share/frama-c

# Copy Ptr2Arr and dg binaries
COPY --chmod=755 --from=ptr2arr-builder /root/Ptr2Arr/build/Ptr2Arr /opt/coar/bin/Ptr2Arr
COPY --chmod=644 --from=ptr2arr-builder /root/Ptr2Arr/ptr2arr_runtime_stubs.h /opt/coar/bin/ptr2arr_runtime_stubs.h
COPY --chmod=755 --from=ptr2arr-builder /root/dg/build /opt/coar/bin/dg

# Copy SemanticAugmentor binaries
COPY --chmod=755 --from=ptr2arr-builder /root/SemanticAugmentor/build/SemanticAugmentor /opt/coar/bin/SemanticAugmentor

# Copy TypeAnnotator binaries
COPY --chmod=755 --from=ptr2arr-builder /root/TypeAnnotator/build/TypeAnnotator /opt/coar/bin/TypeAnnotator

ENV PATH="/opt/coar/bin/dg/tools:/opt/coar/bin/llvm-3.6.2/bin:/opt/coar/bin:${PATH}"

# Copy shared libraries
RUN mkdir -p /opt/coar/lib

COPY --from=ptr2arr-builder /root/dg/build/tools/*.so /opt/coar/lib
COPY --from=ptr2arr-builder /root/dg/build/lib/*.so /opt/coar/lib

RUN mv /usr/lib/x86_64-linux-gnu/libz3.so /opt/coar/lib
RUN mv /opt/apron/lib/ /opt/coar/lib/apron
# The libraries the 24.04 build of coar was linked with.
COPY --from=coar-builder-2404 /home/opam/.opam/5.4/lib/stublibs/libz3.so /opt/coar/lib/libz3.so
COPY --from=coar-builder-2404 /home/opam/.opam/5.4/share/apron/lib/ /opt/coar/lib/apron/
# The z3 and cvc5 executables the floating-point clause checker runs as processes; z3 is
# the one of the opam package that built libz3.so above, so both answer as one version.
COPY --from=coar-builder-2404 /home/opam/.opam/5.4/bin/z3 /opt/coar/bin/z3
COPY --from=cvc5-release /out/cvc5 /opt/coar/bin/cvc5

ENV LD_LIBRARY_PATH="/opt/coar/lib/apron:/opt/coar/lib"

# Copy README.md
RUN cp /root/coar/README.md /opt/coar/README.md

# Consolidate license files for dependencies
COPY script/svcomp/self_contained_zip.license /opt/coar/LICENSE
COPY --from=llvm2kittel-builder /root/llvm2kittel/LICENSE /opt/coar/THIRD_PARTY_LICENSE/llvm2kittel.license
COPY --from=ptr2arr-builder /root/dg/LICENSE /opt/coar/THIRD_PARTY_LICENSE/dg.license
COPY --from=ptr2arrfc-builder /home/opam/out/frama-c.license /opt/coar/THIRD_PARTY_LICENSE/frama-c.license
COPY --from=ptr2arrfc-builder /home/opam/out/frama-c-licenses /opt/coar/THIRD_PARTY_LICENSE/frama-c
COPY --from=cvc5-release /out/cvc5.license /opt/coar/THIRD_PARTY_LICENSE/cvc5.license
COPY --from=cvc5-release /out/licenses /opt/coar/THIRD_PARTY_LICENSE/cvc5
RUN wget -O /opt/coar/THIRD_PARTY_LICENSE/llvm-3.6.2.license https://releases.llvm.org/3.6.2/LICENSE.TXT
RUN wget -O /opt/coar/THIRD_PARTY_LICENSE/llvm-19.1.7.license https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-19.1.7/llvm/LICENSE.TXT
RUN wget -O /opt/coar/THIRD_PARTY_LICENSE/z3.license https://raw.githubusercontent.com/Z3Prover/z3/refs/heads/master/LICENSE.txt
RUN wget -O /opt/coar/THIRD_PARTY_LICENSE/apron.license https://raw.githubusercontent.com/antoinemine/apron/refs/heads/master/COPYING

# Test user for testing under a different user account
# RUN useradd -m testuser

# Copy only gather_dependencies.sh first (for caching purposes)
COPY --chmod=755 script/svcomp/helpers/gather_dependencies.sh /opt/coar/helpers/gather_dependencies.sh
COPY --chmod=755 script/svcomp/helpers/witness_composor.sh /opt/coar/helpers/witness_composor.sh

# Copy libraries and corresponding license files from apt packages
RUN /opt/coar/helpers/gather_dependencies.sh --output=/opt/coar/LICENSE\
        /opt/coar/bin/coar\
        /opt/coar/bin/llvm2kittel\
        /opt/coar/bin/llvm2lts\
        /opt/coar/bin/ptr2arr_fc\
        /opt/coar/bin/llvm-19.1.7/bin/clang-19\
        /opt/coar/bin/dg/a.out\
        /opt/coar/bin/Ptr2Arr\
        /opt/coar/bin/SemanticAugmentor\
        /opt/coar/bin/TypeAnnotator\
        2>&1 | tee /root/coar/gather_dependencies.log

COPY --chmod=755 script/svcomp/helpers /opt/coar/helpers
COPY --chmod=755 script/svcomp/smoketest.sh /opt/coar/smoketest.sh
COPY --chmod=755 script/svcomp/benchmarks /opt/coar/benchmarks
COPY --chmod=755 script/svcomp/WitnessComposor /opt/coar/bin/WitnessComposor/

COPY --chmod=755 script/svcomp/sv-witness /opt/coar/sv-witness

RUN ln -s /opt/coar/helpers/solver_llvm2lts.sh /opt/coar/bin/solver
RUN ln -s /opt/coar/helpers/witness_composor.sh /opt/coar/bin/witness_composor
RUN cp -L /usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2 /opt/coar/lib
RUN mkdir -p /opt/coar/lib/dg && \
    cp -aL /opt/coar/lib/libdg*.so* /opt/coar/lib/dg/ && \
    cp -aL /opt/coar/lib/libLLVM-14.so* /opt/coar/lib/dg/ && \
    cp -aL /opt/coar/lib/libxml2.so.16 /opt/coar/lib/dg/
RUN mkdir -p /opt/coar/lib/deps && \
    cp -aL /opt/coar/lib/libmpfr.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/libgmp.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/libgmpxx.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/libz3.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/libblas.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/liblapack.so* /opt/coar/lib/deps/ && \
    cp -aL /opt/coar/lib/libgfortran.so* /opt/coar/lib/deps/


WORKDIR /root/coar
