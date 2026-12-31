# Una sola imagen con todo lo que hace falta para correr el filtro de ruido,
# en su version simple y en su version en etapas:
#   Lean         compila y revisa las demostraciones
#   z3           resuelve las preguntas .smt2
#   firtool      (CIRCT) compila el FIRRTL a SystemVerilog
#   iverilog     simula el SystemVerilog
#   yosys        compara dos Verilog y traduce el SystemVerilog a las piezas
#                de un chip
#   nextpnr      acomoda esas piezas dentro del chip y dice que tan rapido
#                puede andar el reloj (es lo nuevo de esta demo)
#   python3      vuelve a hacer la cuenta por su cuenta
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

# Lean se baja de su pagina oficial de versiones, en GitHub: un solo archivo
# de unos 530 MB. La version sale del archivo lean-toolchain, el mismo que usa
# quien corre sin Docker. La suma es la que publica GitHub al lado del
# archivo. Es tambien la que fija lambda-hdl en su flake.nix, donde esta
# escrita en la base 32 de Nix. Si se cambia la version, hay que cambiar la
# suma.
# Si la descarga se frena mas de un minuto, curl la corta y se la vuelve a
# pedir desde donde habia quedado, hasta 6 veces. Se hace con un ciclo y no
# con el --retry de curl: el curl de Debian, al reintentar, tira lo bajado y
# empieza de cero.
# No se usa elan, el instalador de Lean: dentro de Docker, en otra maquina,
# su descarga quedo colgada mas de diez minutos.
ARG LEAN_SHA256=57d5c062a6b4bae6fba511a1704aa124dff461c37d0fc94585637fbb7d951b50
ENV PATH=/opt/lean/bin:/opt/firtool/bin:$PATH
COPY lean-toolchain /tmp/lean-toolchain
RUN apt-get update \
 && apt-get install -y --no-install-recommends zstd \
 && rm -rf /var/lib/apt/lists/* \
 && version="$(sed -n 's|^leanprover/lean4:v||p' /tmp/lean-toolchain \
               | tr -d '[:space:]')" \
 && if [ -z "${version}" ]; then \
      echo "lean-toolchain no tiene la forma leanprover/lean4:vX.Y.Z"; \
      exit 1; fi \
 && sitio=https://github.com/leanprover/lean4/releases/download \
 && url="${sitio}/v${version}/lean-${version}-linux.tar.zst" \
 && echo "Bajando Lean ${version}: unos 530 MB. Puede tardar varios minutos." \
 && intento=1 \
 && until curl -fL --no-progress-meter --connect-timeout 30 \
            --speed-limit 10000 --speed-time 60 -C - \
            -o /tmp/lean.tar.zst "${url}"; do \
      if [ "${intento}" -ge 6 ]; then \
        echo "No se pudo bajar Lean: la descarga fallo 6 veces."; \
        echo "Revisar la red y la version que dice lean-toolchain: ${version}."; \
        exit 1; fi; \
      intento=$((intento + 1)); \
      echo "La descarga de Lean se corto. Sigue desde donde quedo:"; \
      echo "intento ${intento} de 6."; \
      sleep 5; \
    done \
 && if ! echo "${LEAN_SHA256}  /tmp/lean.tar.zst" | sha256sum -c -; then \
      echo "La suma del archivo de Lean no es la esperada. Si se cambio la"; \
      echo "version en lean-toolchain, hay que poner en LEAN_SHA256 la suma"; \
      echo "del archivo nuevo."; \
      exit 1; fi \
 && mkdir -p /opt/lean \
 && tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean \
      --strip-components=1 --no-same-owner \
 && rm /tmp/lean.tar.zst \
 && lean --version \
 && lake --version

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
# ../lambda-hdl-serie, que lo usa para una comparacion. Tampoco usa el
# demostrador de Yosys (yosys-smtbmc), que vino con Yosys.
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

# Hasta aca, las capas son las mismas que las de ../lambda-hdl-serie,
# ../lambda-hdl-i2c, ../lambda-hdl-wifi y ../lambda-hdl-guardia. Python no se
# instala aparte: ya vino con la capa de Z3.
#
# nextpnr es lo unico que esta demo instala de mas. Acomoda el circuito
# dentro de un chip iCE40 y dice que tan rapido puede andar el reloj. Trae
# adentro los datos del chip: no hace falta nada mas. Va en una capa propia,
# la ultima antes de copiar la carpeta, para que las de arriba se reusen.
# La version es la de Debian 12; el paso 1 del recorrido la muestra.
RUN apt-get update \
 && apt-get install -y --no-install-recommends nextpnr-ice40 \
 && rm -rf /var/lib/apt/lists/* \
 && nextpnr-ice40 --version

# El filtro. La carpeta .lake (lo ya compilado en la maquina) no entra:
# adentro se baja lambda-hdl y se compila todo de nuevo.
WORKDIR /trabajo
COPY . /trabajo
# Copia de lo generado que esta versionado, para comparar al final.
RUN cp -r salida /salida-del-repo

CMD ["bash", "herramientas/recorrido.sh"]
