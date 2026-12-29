{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs:
        let
          tla2tools = pkgs.fetchurl {
            url = "https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar";
            sha256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88";
          };
        in {
          default = pkgs.mkShell.override { stdenv = pkgs.clangStdenv; } {
            packages = with pkgs; [
              cmake ninja ccache pkg-config llvm
              boost libevent sqlite capnproto
              python3 jdk21_headless elan just git
            ];
            TLA2TOOLS = tla2tools;
            CXX = "clang++";
            CC = "clang";
            shellHook = ''
              [[ $- == *i* && -f tools/completion.sh ]] && source tools/completion.sh
            '';
          };
        });
    };
}
