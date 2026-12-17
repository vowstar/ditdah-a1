# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
{
  description = "DitDah-A1 scalar application processor development";

  inputs = {
    zaozi.url = "github:xinpian-tech/zaozi/6124c26ba317498b5e24c75a956611597a6d568a";
    nixpkgs.follows = "zaozi/nixpkgs";
    flake-utils.follows = "zaozi/flake-utils";
    riscv-dv = {
      url = "github:google/riscv-dv/b7a0b4b0b51346a3c64f159f81ea262d867c14a9";
      flake = false;
    };
    riscv-formal = {
      url = "github:YosysHQ/riscv-formal/2aa7b4934190baeb2ef62b2de414f104b489d3cc";
      flake = false;
    };
  };

  outputs = { self, flake-utils, zaozi, ... }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = zaozi.legacyPackages.${system}.extend (final: prev: {
          mkMavenRepository = args:
            let
              lock = builtins.fromJSON (builtins.readFile args.lockFile);
              metadata = final.lib.filterAttrs (_: artifact:
                builtins.hasAttr "maven-metadata.xml" artifact.files
              ) lock.artifacts;
              pinned = final.lib.mapAttrs (directory: _:
                let
                  prefix = "${directory}/";
                  coordinates = final.lib.filter (path:
                    final.lib.hasPrefix prefix path
                    && !(final.lib.hasInfix "/" (final.lib.removePrefix prefix path))
                  ) (builtins.attrNames lock.artifacts);
                  versions = builtins.sort final.lib.versionOlder
                    (map (final.lib.removePrefix prefix) coordinates);
                  parts = final.lib.splitString "/" directory;
                  artifactId = final.lib.last parts;
                  groupId = final.lib.concatStringsSep "." (final.lib.init parts);
                  latest = final.lib.last versions;
                  xml = final.writeText "pinned-maven-metadata.xml" ''
                    <?xml version="1.0" encoding="UTF-8"?>
                    <metadata>
                      <groupId>${groupId}</groupId><artifactId>${artifactId}</artifactId>
                      <versioning><latest>${latest}</latest><release>${latest}</release>
                        <versions>${final.lib.concatMapStrings (version: "<version>${version}</version>") versions}</versions>
                      </versioning>
                    </metadata>
                  '';
                in final.runCommand "pinned-maven-metadata-${artifactId}" { } ''
                  install -Dm444 ${xml} "$out/${directory}/maven-metadata.xml"
                  sha1sum "$out/${directory}/maven-metadata.xml" | cut -d' ' -f1 \
                    > "$out/${directory}/maven-metadata.xml.sha1"
                  chmod 444 "$out/${directory}/maven-metadata.xml.sha1"
                ''
              ) metadata;
            # Remote version indexes change even when every selected artifact is pinned.
            in prev.mkMavenRepository (pinned // args);
        });
        zaoziSyntheke = pkgs.zaozi.zaozi-assembly.overrideAttrs (_: {
          name = "zaozi-syntheke";
          src = zaozi;
          buildPhase = ''
            mill --no-daemon --offline syntheke.zaoziBackend.assembly + stdlib.jar
          '';
          installPhase = ''
            mkdir -p $out/share/java
            add-determinism -j $NIX_BUILD_CORES out/syntheke/zaoziBackend/assembly.dest/out.jar out/stdlib/jar.dest/out.jar
            mv out/syntheke/zaoziBackend/assembly.dest/out.jar $out/share/java/elaborator.jar
            mv out/stdlib/jar.dest/out.jar $out/share/java/stdlib.jar
          '';
        });
        jar = "${zaoziSyntheke}/share/java/elaborator.jar";
        stdlibJar = "${zaoziSyntheke}/share/java/stdlib.jar";
        javaLibraryPath = "${pkgs.circt-install}/lib:${pkgs.mlir-install}/lib";
        scalaArgs = pkgs.lib.escapeShellArgs [
          "--server=false"
          "--java-home" "${pkgs.jdk25}"
          "--extra-jars" jar
          "--extra-jars" stdlibJar
          "--scala-version" "3.8.4"
          "-O=-experimental"
          "--java-opt" "--enable-native-access=ALL-UNNAMED"
          "--java-opt" "--enable-preview"
          "--java-opt" "-Djava.library.path=${javaLibraryPath}"
        ];
        scalaCompileArgs = pkgs.lib.escapeShellArgs [
          "--server=false"
          "--java-home" "${pkgs.jdk25}"
          "--extra-jars" jar
          "--extra-jars" stdlibJar
          "--scala-version" "3.8.4"
          "-O=-experimental"
        ];
        maven = pkgs.mkMavenRepository { lockFile = "${zaozi}/mtf.lock.json"; };
        runScala = pkgs.writeShellScript "run-ditdah-scala" ''
          set -euo pipefail
          offlineArgs=()
          if [ "''${DITDAH_SCALA_OFFLINE:-0}" = "1" ] || [[ "''${COURSIER_REPOSITORIES:-}" == file://* ]]; then
            offlineArgs=(--power --offline)
          fi
          if [ "$#" -ge 4 ] && [ "$1" = "--main-class" ] && [ -d "$3" ] && [ "$4" = "--" ]; then
            mainClass="$2"
            srcDir="$3"
            shift 4
            cacheBase="''${DITDAH_SCALA_CACHE:-''${XDG_CACHE_HOME:-''${HOME:-/tmp}/.cache}/ditdah-a1-scala}"
            mkdir -p "$cacheBase"
            srcHash=$(
              {
                printf '%s\n' "${pkgs.scala-cli}" ${scalaCompileArgs}
                (cd "$srcDir" && ${pkgs.findutils}/bin/find . -type f -name '*.scala' -print0 \
                  | ${pkgs.coreutils}/bin/sort -z \
                  | ${pkgs.findutils}/bin/xargs -0 ${pkgs.coreutils}/bin/sha256sum)
              } | ${pkgs.coreutils}/bin/sha256sum | ${pkgs.coreutils}/bin/cut -c1-24
            )
            entryDir="$cacheBase/$srcHash"
            lockFile="$cacheBase/$srcHash.lock"
            if [ ! -f "$entryDir/ready" ]; then
              (
                ${pkgs.util-linux}/bin/flock 9
                if [ ! -f "$entryDir/ready" ]; then
                  rm -rf "$entryDir"
                  mkdir -p "$entryDir/ws"
                  trap 'if [ ! -f "$entryDir/ready" ]; then rm -rf "$entryDir"; fi' EXIT
                  ${pkgs.scala-cli}/bin/scala-cli compile "''${offlineArgs[@]}" --print-classpath ${scalaCompileArgs} --workspace "$entryDir/ws" "$srcDir" | ${pkgs.coreutils}/bin/tail -n 1 > "$entryDir/cp.txt"
                  test -s "$entryDir/cp.txt"
                  touch "$entryDir/ready"
                fi
              ) 9>"$lockFile"
            fi
            cpStr=$(<"$entryDir/cp.txt")
            exec ${pkgs.jdk25}/bin/java \
              --enable-native-access=ALL-UNNAMED \
              --enable-preview \
              -Djava.library.path=${javaLibraryPath} \
              -cp "$cpStr" \
              "$mainClass" "$@"
          fi
          scratch="''${DITDAH_SCRATCH_DIR:-}"
          if [ -z "$scratch" ] || [ ! -d "$scratch" ] || [ ! -w "$scratch" ]; then scratch="''${TMPDIR:-/tmp}"; fi
          workspace=$(mktemp -d "$scratch/ditdah-scala-XXXXXX")
          trap 'rm -rf "$workspace"' EXIT
          ${pkgs.scala-cli}/bin/scala-cli run "''${offlineArgs[@]}" ${scalaArgs} --workspace "$workspace" "$@"
        '';
        configure = pkgs.writeShellScriptBin "configure-ditdah-a1" ''
          exec ${runScala} \
            --main-class com.vowstar.ditdah.a1.DitDahA1Config \
            ditdah_a1/src -- "$@"
        '';
        elaborate = pkgs.writeShellScriptBin "elaborate-ditdah-a1" ''
          exec ${runScala} \
            --main-class "com.vowstar.ditdah.a1.''${DITDAH_A1_GENERATOR:-DitDahA1Module}" \
            "$DITDAH_A1_SOURCE" -- "$@"
        '';
        synthekeFpga = pkgs.writeShellScriptBin "syntheke-ditdah-a1-fpga" ''
          exec ${runScala} \
            --main-class com.vowstar.ditdah.a1.DitDahA1SynthekeFpgaMain \
            ditdah_a1/src -- "$@"
        '';
        build = pkgs.writeShellScriptBin "build-ditdah-a1" ''
          set -euo pipefail
          exec python3 scripts/build_rtl.py "$@"
        '';
        yosysSlang = pkgs.stdenv.mkDerivation {
          pname = "yosys-slang";
          version = "3251530";
          src = pkgs.fetchgit {
            url = "https://github.com/povik/yosys-slang";
            rev = "3251530961e0e8a8054098c9bb8376474958944a";
            fetchSubmodules = true;
            hash = "sha256-e3DPddB5dQeA7EvUxO5wl7GwhI6bSoAulADl2MDIk70=";
          };
          nativeBuildInputs = [ pkgs.cmake pkgs.pkg-config pkgs.python3 ];
          buildInputs = [ pkgs.yosys ];
          dontUseCmakeConfigure = true;
          buildPhase = ''
            runHook preBuild
            cmake -S . -B build \
              -DYOSYS_CONFIG=${pkgs.yosys}/bin/yosys-config \
              -DCMAKE_BUILD_TYPE=Release \
              -DSLANG_INCLUDE_TESTS=OFF \
              -DSLANG_USE_CPPTRACE=OFF \
              -DBUILD_TESTING=OFF
            cmake --build build -j$NIX_BUILD_CORES
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            install -Dm755 build/slang.so "$out/share/yosys/plugins/slang.so"
            runHook postInstall
          '';
          passthru.plugin = "slang";
        };
        yosysWithSlang = pkgs.yosys.withPlugins [ yosysSlang ];
        sbyWithSlang = pkgs.sby.override { yosys = yosysWithSlang; };
        configuration = pkgs.runCommand "ditdah-a1-configuration" {
          nativeBuildInputs = [
            pkgs.scala-cli
            maven
          ];
          JAVA_TOOL_OPTIONS = "--enable-preview";
        } ''
          cp -R ${./ditdah_a1/src} source
          chmod -R u+w source
          cd source
          export COURSIER_CACHE="$NIX_BUILD_TOP/coursier-cache"
          mkdir -p "$out"
          scala-cli run --power --offline ${scalaArgs} \
            --main-class com.vowstar.ditdah.a1.DitDahA1Config \
            . -- --check
          scala-cli run --power --offline ${scalaArgs} \
            --main-class com.vowstar.ditdah.a1.DitDahA1Config \
            . -- --output "$out/ditdah_a1_config.json"
        '';
      in {
        packages.default = configuration;
        apps.default = {
          type = "app";
          program = "${configure}/bin/configure-ditdah-a1";
        };
        devShells.default = pkgs.mkShell {
          buildInputs = [
            configure elaborate synthekeFpga build pkgs.scala-cli pkgs.circt-install pkgs.mlir-install
            pkgs.jextract pkgs.verilator pkgs.iverilog yosysWithSlang sbyWithSlang pkgs.z3 pkgs.bitwuzla
            pkgs.pkgsCross.riscv64-embedded.buildPackages.gdb
            (pkgs.python313.withPackages (ps: [ ps.pytest ps.click ps.pyelftools ps.cocotb ]))
          ];
          env = {
            RISCV_FORMAL_DIR = self.inputs.riscv-formal.outPath;
            YOSYS_SLANG_PLUGIN = "${yosysSlang}/share/yosys/plugins/slang.so";
            DITDAH_JAVA = "${pkgs.jdk25}/bin/java";
            ZAOZI_JAR = jar;
            CIRCT_INSTALL_PATH = pkgs.circt-install;
            MLIR_INSTALL_PATH = pkgs.mlir-install;
            JEXTRACT_INSTALL_PATH = pkgs.jextract;
            JAVA_TOOL_OPTIONS = "--enable-preview -Djextract.decls.per.header=65535";
          };
        };
        devShells.release = pkgs.mkShell {
          buildInputs = [
            configure elaborate build maven pkgs.scala-cli pkgs.circt-install pkgs.mlir-install
            pkgs.verilator pkgs.python313 pkgs.reuse pkgs.git
          ];
          env = {
            DITDAH_JAVA = "${pkgs.jdk25}/bin/java";
            DITDAH_SCALA_OFFLINE = "1";
            ZAOZI_JAR = jar;
            CIRCT_INSTALL_PATH = pkgs.circt-install;
            MLIR_INSTALL_PATH = pkgs.mlir-install;
            JAVA_TOOL_OPTIONS = "--enable-preview";
            PYTHONDONTWRITEBYTECODE = "1";
          };
        };
      }
    );
}
