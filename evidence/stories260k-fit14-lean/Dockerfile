FROM ubuntu:24.04@sha256:541f4bc68ba6724c7bbf055e3f8e9fd1be134f690a5521a22e7904249ed82f09

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update --snapshot 20261221T000000Z \
    && apt-get install --snapshot 20261221T000000Z -y --no-install-recommends \
        ca-certificates curl git build-essential python3 iverilog zstd \
    && rm -rf /var/lib/apt/lists/*

# Use the release archive directly. Verify it before unpacking or running Lean.
ENV PATH="/opt/lean/bin:${PATH}"
COPY lean-toolchain /tmp/lean-toolchain
RUN set -eu; \
    test "$(cat /tmp/lean-toolchain)" = 'leanprover/lean4:v4.36.0'; \
    case "$(dpkg --print-architecture)" in \
        amd64) platform=linux; digest=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;; \
        arm64) platform=linux_aarch64; digest=35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726 ;; \
        *) echo 'Expected Linux amd64 or arm64' >&2; exit 1 ;; \
    esac; \
    curl -fsSL --retry 3 -o /tmp/lean.tar.zst \
        "https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-${platform}.tar.zst"; \
    echo "$digest  /tmp/lean.tar.zst" | sha256sum -c -; \
    mkdir /opt/lean; \
    tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean; \
    rm /tmp/lean.tar.zst /tmp/lean-toolchain; \
    lean --version; \
    lake --version

WORKDIR /workspace
