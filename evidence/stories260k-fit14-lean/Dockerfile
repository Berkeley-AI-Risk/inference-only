FROM ubuntu:24.04@sha256:541f4bc68ba6724c7bbf055e3f8e9fd1be134f690a5521a22e7904249ed82f09

ENV DEBIAN_FRONTEND=noninteractive
# Bootstrap HTTPS from the same signed snapshot without installing a live package.
ADD --checksum=sha256:6feae1120bdccd6ed2c8895b965f83868e6d9bbe02ea95a37c1546ac86608364 \
    https://snapshot.ubuntu.com/ubuntu/20261221T000000Z/pool/main/c/ca-certificates/ca-certificates_20261130ubuntu0.24.04.1_all.deb /tmp/ca.deb
RUN dpkg-deb -x /tmp/ca.deb /tmp/ca \
    && cat /tmp/ca/usr/share/ca-certificates/mozilla/*.crt > /tmp/ca.pem \
    && sources=/etc/apt/sources.list.d/ubuntu.sources \
    && sed -i.orig 's|^URIs: .*|URIs: https://snapshot.ubuntu.com/ubuntu/20261221T000000Z/|' "$sources" \
    && apt-get -o Acquire::https::CAInfo=/tmp/ca.pem update --error-on=any \
    && apt-get -o Acquire::https::CAInfo=/tmp/ca.pem install -y --no-install-recommends \
        ca-certificates curl git build-essential python3 iverilog zstd \
    && mv "$sources.orig" "$sources" \
    && rm -rf /tmp/ca.deb /tmp/ca /tmp/ca.pem /var/lib/apt/lists/*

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
