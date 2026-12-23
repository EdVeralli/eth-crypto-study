# Una sola imagen con todo lo que hace falta para correr la alarma de gas:
#   elan + Lean  compila y revisa las demostraciones
#   z3           resuelve los pedidos .smt2
#   firtool      (CIRCT) compila el FIRRTL a SystemVerilog
#   iverilog     simula el SystemVerilog
#   yosys        traduce el SystemVerilog a las piezas de un chip
# La arma y la corre ./correr-en-docker.sh.
FROM debian:bookworm-slim

RUN apt-get update \
 && apt-get install -y --no-install-recommends z3 iverilog curl ca-certificates git \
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

# elan es el instalador oficial de Lean. La version de Lean sale del archivo
# lean-toolchain, el mismo que usa quien corre sin Docker.
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:/opt/firtool/bin:$PATH
COPY lean-toolchain /tmp/lean-toolchain
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain "$(cat /tmp/lean-toolchain)" \
 && lean --version

# Yosys va en una capa propia, despues de Lean: asi las capas de arriba son
# las mismas que las de la imagen de ../lambda-hdl y Docker las reusa.
RUN apt-get update \
 && apt-get install -y --no-install-recommends yosys \
 && rm -rf /var/lib/apt/lists/*

# La alarma. La carpeta .lake (lo ya compilado en la maquina) no entra:
# adentro se baja lambda-hdl y se compila todo de nuevo.
WORKDIR /trabajo
COPY . /trabajo
# Copia de lo generado que esta versionado, para comparar al final.
RUN cp -r salida /salida-del-repo

CMD ["bash", "herramientas/recorrido.sh"]
