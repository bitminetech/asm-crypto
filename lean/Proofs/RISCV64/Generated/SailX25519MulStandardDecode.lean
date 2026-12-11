import Proofs.RISCV64.Generated.SailX25519MulStandardDecode0
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode1
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode2
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode3
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode4
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode5
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode6
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode7
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode8
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode9
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode10
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode11
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode12
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode13
import Proofs.RISCV64.Generated.SailX25519MulStandardDecode14

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 65536 in
theorem x25519MulStandardDecode (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (inside : i < Crypto.X25519.Mul.Standard.RISCV64.instructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.X25519.Mul.Standard.RISCV64.instructions s i := by
  have all : x25519MulStandardStarts0 ++ x25519MulStandardStarts1 ++ x25519MulStandardStarts2 ++ x25519MulStandardStarts3 ++ x25519MulStandardStarts4 ++ x25519MulStandardStarts5 ++ x25519MulStandardStarts6 ++ x25519MulStandardStarts7 ++ x25519MulStandardStarts8 ++ x25519MulStandardStarts9 ++ x25519MulStandardStarts10 ++ x25519MulStandardStarts11 ++ x25519MulStandardStarts12 ++ x25519MulStandardStarts13 ++ x25519MulStandardStarts14 =
      List.range Crypto.X25519.Mul.Standard.RISCV64.instructions.length := by decide +kernel
  have selected : i ∈ x25519MulStandardStarts0 ++ x25519MulStandardStarts1 ++ x25519MulStandardStarts2 ++ x25519MulStandardStarts3 ++ x25519MulStandardStarts4 ++ x25519MulStandardStarts5 ++ x25519MulStandardStarts6 ++ x25519MulStandardStarts7 ++ x25519MulStandardStarts8 ++ x25519MulStandardStarts9 ++ x25519MulStandardStarts10 ++ x25519MulStandardStarts11 ++ x25519MulStandardStarts12 ++ x25519MulStandardStarts13 ++ x25519MulStandardStarts14 := by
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
                            · exact x25519MulStandardDecodePart0 s profile i selected
                            · exact x25519MulStandardDecodePart1 s profile i hit
                          · exact x25519MulStandardDecodePart2 s profile i hit
                        · exact x25519MulStandardDecodePart3 s profile i hit
                      · exact x25519MulStandardDecodePart4 s profile i hit
                    · exact x25519MulStandardDecodePart5 s profile i hit
                  · exact x25519MulStandardDecodePart6 s profile i hit
                · exact x25519MulStandardDecodePart7 s profile i hit
              · exact x25519MulStandardDecodePart8 s profile i hit
            · exact x25519MulStandardDecodePart9 s profile i hit
          · exact x25519MulStandardDecodePart10 s profile i hit
        · exact x25519MulStandardDecodePart11 s profile i hit
      · exact x25519MulStandardDecodePart12 s profile i hit
    · exact x25519MulStandardDecodePart13 s profile i hit
  · exact x25519MulStandardDecodePart14 s profile i hit

end Crypto.RISCV64.SailPort
