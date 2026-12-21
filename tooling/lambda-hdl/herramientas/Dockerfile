# Herramientas de afuera para comprobar lo que genera el ejemplo:
#   z3       resuelve los pedidos .smt2
#   firtool  (CIRCT) compila el FIRRTL a SystemVerilog
#   iverilog simula el SystemVerilog
# Lean NO corre aca adentro: corre en la maquina, con elan.
FROM debian:bookworm-slim

RUN apt-get update \
 && apt-get install -y --no-install-recommends z3 iverilog curl ca-certificates \
 && rm -rf /var/lib/apt/lists/*

# firtool 1.163.0 es la version que nombra el flake.nix de lambda-hdl.
# La suma es la que publica CIRCT al lado del archivo.
ARG FIRTOOL_VERSION=1.163.0
ARG FIRTOOL_SHA256=6b67bef4afe08e670b8443d2d6b4a0fe0712eb032620e412f07234a52a8f2b0e
RUN curl -sSL -o /tmp/firtool.tar.gz \
      https://github.com/llvm/circt/releases/download/firtool-${FIRTOOL_VERSION}/firrtl-bin-linux-x64.tar.gz \
 && echo "${FIRTOOL_SHA256}  /tmp/firtool.tar.gz" | sha256sum -c - \
 && mkdir -p /opt/firtool \
 && tar -xzf /tmp/firtool.tar.gz -C /opt/firtool --strip-components=1 \
 && rm /tmp/firtool.tar.gz \
 && /opt/firtool/bin/firtool --version

ENV PATH=/opt/firtool/bin:$PATH
WORKDIR /trabajo
