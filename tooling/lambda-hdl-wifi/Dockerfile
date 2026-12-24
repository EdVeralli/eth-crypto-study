# Una sola imagen con todo lo que hace falta para correr la trama WiFi:
#   elan + Lean  compila y revisa las demostraciones
#   z3           resuelve los pedidos .smt2
#   firtool      (CIRCT) compila el FIRRTL a SystemVerilog
#   iverilog     simula el SystemVerilog
#   yosys        traduce el SystemVerilog a las piezas de un chip
#   python3      calcula el control de errores por su cuenta (zlib)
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

# Hasta aca, las capas son las mismas que las de ../lambda-hdl-alarma.
#
# Z3 5.4.1 es la version que fija lambda-hdl (por su flake.lock). Se baja de
# PyPI (paquete z3-solver) y se controla la suma del archivo. Queda en
# /usr/local/bin/z3, que esta antes en el PATH.
# El Z3 que trae Debian, el 4.8.12, queda instalado en /usr/bin/z3. Esta demo
# no lo usa: esta para que estas capas sean las mismas que las de
# ../lambda-hdl-serie, que lo usa para una comparacion.
ARG Z3_VERSION=5.4.1.0
ARG Z3_SHA256=e680ce083683abca5d07c3e55c2f620ff9a29cb91c548eeeea27ae29e8060522
RUN apt-get update \
 && apt-get install -y --no-install-recommends python3-venv \
 && rm -rf /var/lib/apt/lists/* \
 && python3 -m venv /opt/z3 \
 && echo "z3-solver==${Z3_VERSION} --hash=sha256:${Z3_SHA256}" > /tmp/z3.txt \
 && /opt/z3/bin/pip install --no-cache-dir --require-hashes -r /tmp/z3.txt \
 && rm /tmp/z3.txt \
 && ln -s /opt/z3/bin/z3 /usr/local/bin/z3 \
 && z3 --version \
 && /usr/bin/z3 --version

# Hasta aca, las capas son las mismas que las de ../lambda-hdl-serie y
# ../lambda-hdl-i2c. Python no se instala aparte: ya vino con la capa de Z3.
#
# La trama WiFi. La carpeta .lake (lo ya compilado en la maquina) no entra:
# adentro se baja lambda-hdl y se compila todo de nuevo.
WORKDIR /trabajo
COPY . /trabajo
# Copia de lo generado que esta versionado, para comparar al final.
RUN cp -r salida /salida-del-repo

CMD ["bash", "herramientas/recorrido.sh"]
