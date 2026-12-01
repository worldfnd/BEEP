{
  description = "BEEP paper and Lean 4 development shell";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { nixpkgs, ... }: {
    devShells = nixpkgs.lib.genAttrs [
      "aarch64-darwin"
      "x86_64-darwin"
      "aarch64-linux"
      "x86_64-linux"
    ] (system:
      let pkgs = nixpkgs.legacyPackages.${system};
      in {
        default = pkgs.mkShell {
          # Elan selects Lean and Lake from lean/lean-toolchain for the Lake project.
          packages = [ pkgs.typst pkgs.tinymist pkgs.elan pkgs.git ];
        };
      });
  };
}
