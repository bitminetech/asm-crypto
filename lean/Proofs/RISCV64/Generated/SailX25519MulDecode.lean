import Proofs.RISCV64.Generated.SailX25519MulDecode0
import Proofs.RISCV64.Generated.SailX25519MulDecode1
import Proofs.RISCV64.Generated.SailX25519MulDecode2
import Proofs.RISCV64.Generated.SailX25519MulDecode3
import Proofs.RISCV64.Generated.SailX25519MulDecode4
import Proofs.RISCV64.Generated.SailX25519MulDecode5
import Proofs.RISCV64.Generated.SailX25519MulDecode6
import Proofs.RISCV64.Generated.SailX25519MulDecode7
import Proofs.RISCV64.Generated.SailX25519MulDecode8
import Proofs.RISCV64.Generated.SailX25519MulDecode9
import Proofs.RISCV64.Generated.SailX25519MulDecode10
import Proofs.RISCV64.Generated.SailX25519MulDecode11
import Proofs.RISCV64.Generated.SailX25519MulDecode12
import Proofs.RISCV64.Generated.SailX25519MulDecode13
import Proofs.RISCV64.Generated.SailX25519MulDecode14

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 65536 in
theorem x25519MulDecode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (inside : i < Crypto.X25519.Mul.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.RISCV64.instructions s i := by
  have all : x25519MulStarts0 ++ x25519MulStarts1 ++ x25519MulStarts2 ++ x25519MulStarts3 ++ x25519MulStarts4 ++ x25519MulStarts5 ++ x25519MulStarts6 ++ x25519MulStarts7 ++ x25519MulStarts8 ++ x25519MulStarts9 ++ x25519MulStarts10 ++ x25519MulStarts11 ++ x25519MulStarts12 ++ x25519MulStarts13 ++ x25519MulStarts14 =
      List.range Crypto.X25519.Mul.RISCV64.instructions.length := by decide +kernel
  have selected : i ∈ x25519MulStarts0 ++ x25519MulStarts1 ++ x25519MulStarts2 ++ x25519MulStarts3 ++ x25519MulStarts4 ++ x25519MulStarts5 ++ x25519MulStarts6 ++ x25519MulStarts7 ++ x25519MulStarts8 ++ x25519MulStarts9 ++ x25519MulStarts10 ++ x25519MulStarts11 ++ x25519MulStarts12 ++ x25519MulStarts13 ++ x25519MulStarts14 := by
    rw [all]
    exact List.mem_range.mpr inside
  rcases List.mem_append.mp selected with selected | hit
  · rcases List.mem_append.mp selected with selected | hit
    · rcases List.mem_append.mp selected with selected | hit
      · rcases List.mem_append.mp selected with selected | hit
        · rcases List.mem_append.mp selected with selected | hit
          · rcases List.mem_append.mp selected with selected | hit
            · rcases List.mem_append.mp selected with selected | hit
              · rcases List.mem_append.mp selected with selected | hit
                · rcases List.mem_append.mp selected with selected | hit
                  · rcases List.mem_append.mp selected with selected | hit
                    · rcases List.mem_append.mp selected with selected | hit
                      · rcases List.mem_append.mp selected with selected | hit
                        · rcases List.mem_append.mp selected with selected | hit
                          · rcases List.mem_append.mp selected with selected | hit
                            · exact x25519MulDecodePart0 s profile i selected
                            · exact x25519MulDecodePart1 s profile i hit
                          · exact x25519MulDecodePart2 s profile i hit
                        · exact x25519MulDecodePart3 s profile i hit
                      · exact x25519MulDecodePart4 s profile i hit
                    · exact x25519MulDecodePart5 s profile i hit
                  · exact x25519MulDecodePart6 s profile i hit
                · exact x25519MulDecodePart7 s profile i hit
              · exact x25519MulDecodePart8 s profile i hit
            · exact x25519MulDecodePart9 s profile i hit
          · exact x25519MulDecodePart10 s profile i hit
        · exact x25519MulDecodePart11 s profile i hit
      · exact x25519MulDecodePart12 s profile i hit
    · exact x25519MulDecodePart13 s profile i hit
  · exact x25519MulDecodePart14 s profile i hit

end Crypto.RISCV64.SailPort
