import Models.KzgBitReversalImage
import Models.RISCV64SailDecodePoly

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

private theorem bit_reversal_agrees_0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 0 := by
  sail_decode16 (0xc22d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 0)

private theorem bit_reversal_agrees_1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 1 := by
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 1)

private theorem bit_reversal_agrees_2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 2 := by
  sail_decode16 (0x832e#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 2)

private theorem bit_reversal_agrees_3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 3 := by
  sail_decode32 (0x135313#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 3)

private theorem bit_reversal_agrees_4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 4 := by
  sail_decode32 (0x30463#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 4)

private theorem bit_reversal_agrees_5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 5 := by
  sail_decode16 (0x285#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 5)

private theorem bit_reversal_agrees_6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 6 := by
  sail_decode16 (0xbfdd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 6)

private theorem bit_reversal_agrees_7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 7 := by
  sail_decode16 (0x8696#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 7)

private theorem bit_reversal_agrees_8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 8 := by
  sail_decode16 (0x4701#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 8)

private theorem bit_reversal_agrees_9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 9 := by
  sail_decode16 (0x87ba#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 9)

private theorem bit_reversal_agrees_10 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 10 := by
  sail_decode16 (0x8836#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 10)

private theorem bit_reversal_agrees_11 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 11 := by
  sail_decode16 (0x4881#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 11)

private theorem bit_reversal_agrees_12 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 12 := by
  sail_decode32 (0x80a63#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 12)

private theorem bit_reversal_agrees_13 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 13 := by
  sail_decode16 (0x886#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 13)

private theorem bit_reversal_agrees_14 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 14 := by
  sail_decode32 (0x17f313#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 14)

private theorem bit_reversal_agrees_15 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 15 := by
  sail_decode32 (0x68e8b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 15)

private theorem bit_reversal_agrees_16 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 16 := by
  sail_decode16 (0x8385#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 16)

private theorem bit_reversal_agrees_17 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 17 := by
  sail_decode16 (0x187d#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 17)

private theorem bit_reversal_agrees_18 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 18 := by
  sail_decode16 (0xb7fd#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 18)

private theorem bit_reversal_agrees_19 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 19 := by
  sail_decode32 (0x3177663#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 19)

private theorem bit_reversal_agrees_20 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 20 := by
  sail_decode32 (0x2c707b3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 20)

private theorem bit_reversal_agrees_21 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 21 := by
  sail_decode16 (0x97aa#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 21)

private theorem bit_reversal_agrees_22 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 22 := by
  sail_decode32 (0x2c88833#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 22)

private theorem bit_reversal_agrees_23 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 23 := by
  sail_decode16 (0x982a#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 23)

private theorem bit_reversal_agrees_24 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 24 := by
  sail_decode16 (0x8e32#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 24)

private theorem bit_reversal_agrees_25 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 25 := by
  sail_decode32 (0x7be83#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 25)

private theorem bit_reversal_agrees_26 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 26 := by
  sail_decode32 (0x83f03#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 26)

private theorem bit_reversal_agrees_27 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 27 := by
  sail_decode32 (0x1e7b023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 27)

private theorem bit_reversal_agrees_28 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 28 := by
  sail_decode32 (0x1d83023#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 28)

private theorem bit_reversal_agrees_29 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 29 := by
  sail_decode16 (0x7a1#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 29)

private theorem bit_reversal_agrees_30 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 30 := by
  sail_decode16 (0x821#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 30)

private theorem bit_reversal_agrees_31 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 31 := by
  sail_decode16 (0x1e61#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 31)

private theorem bit_reversal_agrees_32 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 32 := by
  sail_decode32 (0xfe0e15e3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 32)

private theorem bit_reversal_agrees_33 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 33 := by
  sail_decode16 (0x705#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 33)

private theorem bit_reversal_agrees_34 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 34 := by
  sail_decode32 (0xfab76ce3#32) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 34)

private theorem bit_reversal_agrees_35 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s 35 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun idx => Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions[idx]!) 35)

def kzgBitReversalStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

theorem kzgBitReversalDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgBitReversalStarts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_15 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_17 s profile) (
   (by simp)))))))))))))))))))) off h

def kzgBitReversalStarts1 : List Nat := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

theorem kzgBitReversalDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgBitReversalStarts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_31 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s) (bit_reversal_agrees_35 s profile) (
   (by simp)))))))))))))))))))) off h

def kzgBitReversalStarts : List Nat := kzgBitReversalStarts0 ++ kzgBitReversalStarts1

theorem kzgBitReversalDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgBitReversalStarts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.KzgBitReversal.riscvInstructions) s off := by
  unfold kzgBitReversalStarts at h
  rcases List.mem_append.mp h with h0 | h1
  · exact kzgBitReversalDecodePart0 s profile off h0
  · exact kzgBitReversalDecodePart1 s profile off h1

end Crypto.RISCV64.SailPort
