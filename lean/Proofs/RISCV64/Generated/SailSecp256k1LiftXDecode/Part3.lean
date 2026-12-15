import Models.RISCV64SailDecodePoly
import Models.Secp256k1LiftXImage

namespace Crypto.RISCV64.SailPort
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_e1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe1 := by
  sail_decode16 (0x64ce#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe2 := by
  sail_decode16 (0x696e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe3 := by
  sail_decode16 (0x798e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe4 := by
  sail_decode16 (0x7a2e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe5 := by
  sail_decode16 (0x7ace#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe6 := by
  sail_decode16 (0x7b6e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe7 := by
  sail_decode16 (0x6b92#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe8 := by
  sail_decode16 (0x6c32#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xe9 := by
  sail_decode16 (0x6cd2#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xea := by
  sail_decode16 (0x6d72#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xeb := by
  sail_decode16 (0x7d92#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xeb)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xec := by
  sail_decode16 (0x6155#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xec)

private theorem agrees_ed (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s 0xed := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions[idx]!) 0xed)

def secp256k1liftxDecodeStarts3 : List Nat := [0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed]

theorem secp256k1liftxDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ secp256k1liftxDecodeStarts3) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_eb s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_ec s profile) (
      agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Secp256k1.LiftXImage.RISCV64.instructions) s) (agrees_ed s profile) (
      (by simp))))))))))))))) off h

end Crypto.RISCV64.SailPort
