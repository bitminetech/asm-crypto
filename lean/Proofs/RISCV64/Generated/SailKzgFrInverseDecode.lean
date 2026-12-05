import Proofs.KzgFrInverse.RISCVCode

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 8192
set_option maxHeartbeats 13000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | later
  · exact h
  · exact hs off later

private theorem fr_inverse_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 0 := by
  sail_decode16 (0x7159#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 0)

private theorem fr_inverse_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 1 := by
  sail_decode16 (0xe006#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 1)

private theorem fr_inverse_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 2 := by
  sail_decode16 (0xe422#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 2)

private theorem fr_inverse_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 3 := by
  sail_decode16 (0xe826#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 3)

private theorem fr_inverse_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 4 := by
  sail_decode16 (0xec4a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 4)

private theorem fr_inverse_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 5 := by
  sail_decode16 (0xf04e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 5)

private theorem fr_inverse_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 6 := by
  sail_decode16 (0xf452#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 6)

private theorem fr_inverse_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 7 := by
  sail_decode16 (0xf856#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 7)

private theorem fr_inverse_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 8 := by
  sail_decode16 (0xfc5a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 8)

private theorem fr_inverse_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 9 := by
  sail_decode16 (0xe0de#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 9)

private theorem fr_inverse_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 10 := by
  sail_decode16 (0xe4e2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 10)

private theorem fr_inverse_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 11 := by
  sail_decode16 (0xe8e6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 11)

private theorem fr_inverse_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 12 := by
  sail_decode16 (0xecea#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 12)

private theorem fr_inverse_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 13 := by
  sail_decode16 (0xf0ee#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 13)

private theorem fr_inverse_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 14 := by
  sail_decode32 (0x4617#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 14)

private theorem fr_inverse_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 15 := by
  sail_decode32 (0x39460613#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 15)

private theorem fr_inverse_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 16 := by
  sail_decode32 (0xeedff0ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 16)

private theorem fr_inverse_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 17 := by
  sail_decode16 (0x6082#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 17)

private theorem fr_inverse_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 18 := by
  sail_decode16 (0x6422#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 18)

private theorem fr_inverse_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 19 := by
  sail_decode16 (0x64c2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 19)

private theorem fr_inverse_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 20 := by
  sail_decode16 (0x6962#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 20)

private theorem fr_inverse_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 21 := by
  sail_decode16 (0x7982#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 21)

private theorem fr_inverse_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 22 := by
  sail_decode16 (0x7a22#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 22)

private theorem fr_inverse_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 23 := by
  sail_decode16 (0x7ac2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 23)

private theorem fr_inverse_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 24 := by
  sail_decode16 (0x7b62#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 24)

private theorem fr_inverse_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 25 := by
  sail_decode16 (0x6b86#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 25)

private theorem fr_inverse_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 26 := by
  sail_decode16 (0x6c26#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 26)

private theorem fr_inverse_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 27 := by
  sail_decode16 (0x6cc6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 27)

private theorem fr_inverse_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 28 := by
  sail_decode16 (0x6d66#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 28)

private theorem fr_inverse_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 29 := by
  sail_decode16 (0x7d86#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 29)

private theorem fr_inverse_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 30 := by
  sail_decode16 (0x6165#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 30)

private theorem fr_inverse_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 31 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 31)

private theorem fr_inverse_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 32 := by
  sail_decode16 (0x7171#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 32)

private theorem fr_inverse_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 33 := by
  sail_decode16 (0xe086#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 33)

private theorem fr_inverse_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 34 := by
  sail_decode16 (0xe4a2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 34)

private theorem fr_inverse_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 35 := by
  sail_decode16 (0xe8a6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 35)

private theorem fr_inverse_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 36 := by
  sail_decode16 (0xecca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 36)

private theorem fr_inverse_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 37 := by
  sail_decode16 (0xf0ce#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 37)

private theorem fr_inverse_agrees_38 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 38 := by
  sail_decode16 (0xf4d2#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 38)

private theorem fr_inverse_agrees_39 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 39 := by
  sail_decode16 (0xf8d6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 39)

private theorem fr_inverse_agrees_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 40 := by
  sail_decode16 (0xfcda#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 40)

private theorem fr_inverse_agrees_41 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 41 := by
  sail_decode16 (0xe15e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 41)

private theorem fr_inverse_agrees_42 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 42 := by
  sail_decode16 (0xe562#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 42)

private theorem fr_inverse_agrees_43 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 43 := by
  sail_decode16 (0xe966#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 43)

private theorem fr_inverse_agrees_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 44 := by
  sail_decode16 (0xed6a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 44)

private theorem fr_inverse_agrees_45 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 45 := by
  sail_decode16 (0xf16e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 45)

private theorem fr_inverse_agrees_46 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 46 := by
  sail_decode16 (0x84aa#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 46)

private theorem fr_inverse_agrees_47 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 47 := by
  sail_decode16 (0x8932#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 47)

private theorem fr_inverse_agrees_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 48 := by
  sail_decode16 (0x8eae#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 48)

private theorem fr_inverse_agrees_49 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 49 := by
  sail_decode32 (0x2010f13#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 49)

private theorem fr_inverse_agrees_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 50 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 50)

private theorem fr_inverse_agrees_51 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 51 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 51)

private theorem fr_inverse_agrees_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 52 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 52)

private theorem fr_inverse_agrees_53 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 53 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 53)

private theorem fr_inverse_agrees_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 54 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 54)

private theorem fr_inverse_agrees_55 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 55 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 55)

private theorem fr_inverse_agrees_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 56 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 56)

private theorem fr_inverse_agrees_57 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 57 := by
  sail_decode32 (0x4e97#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 57)

private theorem fr_inverse_agrees_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 58 := by
  sail_decode32 (0x3fee8e93#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 58)

private theorem fr_inverse_agrees_59 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 59 := by
  sail_decode32 (0x28e8e93#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 59)

private theorem fr_inverse_agrees_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 60 := by
  sail_decode16 (0x8f0a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 60)

private theorem fr_inverse_agrees_61 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 61 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 61)

private theorem fr_inverse_agrees_62 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 62 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 62)

private theorem fr_inverse_agrees_63 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 63 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 63)

private theorem fr_inverse_agrees_64 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 64 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 64)

private theorem fr_inverse_agrees_65 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 65 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 65)

private theorem fr_inverse_agrees_66 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 66 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 66)

private theorem fr_inverse_agrees_67 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 67 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 67)

private theorem fr_inverse_agrees_68 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 68 := by
  sail_decode32 (0xff00993#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 68)

private theorem fr_inverse_agrees_69 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 69 := by
  sail_decode32 (0x69d293#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 69)

private theorem fr_inverse_agrees_70 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 70 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 70)

private theorem fr_inverse_agrees_71 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 71 := by
  sail_decode16 (0x92ca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 71)

private theorem fr_inverse_agrees_72 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 72 := by
  sail_decode32 (0x2b283#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 72)

private theorem fr_inverse_agrees_73 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 73 := by
  sail_decode32 (0x132d2b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 73)

private theorem fr_inverse_agrees_74 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 74 := by
  sail_decode32 (0x12f293#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 74)

private theorem fr_inverse_agrees_75 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 75 := by
  sail_decode32 (0x29663#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 75)

private theorem fr_inverse_agrees_76 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 76 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 76)

private theorem fr_inverse_agrees_77 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 77 := by
  sail_decode32 (0xfe09d3e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 77)

private theorem fr_inverse_agrees_78 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 78 := by
  sail_decode16 (0xa815#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 78)

private theorem fr_inverse_agrees_79 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 79 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 79)

private theorem fr_inverse_agrees_80 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 80 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 80)

private theorem fr_inverse_agrees_81 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 81 := by
  sail_decode16 (0x860a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 81)

private theorem fr_inverse_agrees_82 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 82 := by
  sail_decode32 (0xfcaff0ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 82)

private theorem fr_inverse_agrees_83 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 83 := by
  sail_decode32 (0x69d293#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 83)

private theorem fr_inverse_agrees_84 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 84 := by
  sail_decode16 (0x28e#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 84)

private theorem fr_inverse_agrees_85 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 85 := by
  sail_decode16 (0x92ca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 85)

private theorem fr_inverse_agrees_86 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 86 := by
  sail_decode32 (0x2b283#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 86)

private theorem fr_inverse_agrees_87 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 87 := by
  sail_decode32 (0x132d2b3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 87)

private theorem fr_inverse_agrees_88 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 88 := by
  sail_decode32 (0x12f293#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 88)

private theorem fr_inverse_agrees_89 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 89 := by
  sail_decode32 (0x28763#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 89)

private theorem fr_inverse_agrees_90 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 90 := by
  sail_decode16 (0x850a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 90)

private theorem fr_inverse_agrees_91 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 91 := by
  sail_decode16 (0x858a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 91)

private theorem fr_inverse_agrees_92 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 92 := by
  sail_decode16 (0x1010#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 92)

private theorem fr_inverse_agrees_93 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 93 := by
  sail_decode32 (0xfa8ff0ef#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 93)

private theorem fr_inverse_agrees_94 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 94 := by
  sail_decode16 (0x19fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 94)

private theorem fr_inverse_agrees_95 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 95 := by
  sail_decode32 (0xfc09d9e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 95)

private theorem fr_inverse_agrees_96 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 96 := by
  sail_decode16 (0x8e8a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 96)

private theorem fr_inverse_agrees_97 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 97 := by
  sail_decode16 (0x8f26#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 97)

private theorem fr_inverse_agrees_98 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 98 := by
  sail_decode16 (0x4391#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 98)

private theorem fr_inverse_agrees_99 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 99 := by
  sail_decode32 (0xebe03#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 99)

private theorem fr_inverse_agrees_100 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 100 := by
  sail_decode32 (0x1cf3023#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 100)

private theorem fr_inverse_agrees_101 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 101 := by
  sail_decode16 (0xea1#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 101)

private theorem fr_inverse_agrees_102 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 102 := by
  sail_decode16 (0xf21#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 102)

private theorem fr_inverse_agrees_103 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 103 := by
  sail_decode16 (0x13fd#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 103)

private theorem fr_inverse_agrees_104 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 104 := by
  sail_decode32 (0xfe0399e3#32) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 104)

private theorem fr_inverse_agrees_105 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 105 := by
  sail_decode16 (0x6086#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 105)

private theorem fr_inverse_agrees_106 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 106 := by
  sail_decode16 (0x6426#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 106)

private theorem fr_inverse_agrees_107 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 107 := by
  sail_decode16 (0x64c6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 107)

private theorem fr_inverse_agrees_108 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 108 := by
  sail_decode16 (0x6966#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 108)

private theorem fr_inverse_agrees_109 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 109 := by
  sail_decode16 (0x7986#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 109)

private theorem fr_inverse_agrees_110 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 110 := by
  sail_decode16 (0x7a26#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 110)

private theorem fr_inverse_agrees_111 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 111 := by
  sail_decode16 (0x7ac6#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 111)

private theorem fr_inverse_agrees_112 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 112 := by
  sail_decode16 (0x7b66#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 112)

private theorem fr_inverse_agrees_113 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 113 := by
  sail_decode16 (0x6b8a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 113)

private theorem fr_inverse_agrees_114 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 114 := by
  sail_decode16 (0x6c2a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 114)

private theorem fr_inverse_agrees_115 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 115 := by
  sail_decode16 (0x6cca#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 115)

private theorem fr_inverse_agrees_116 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 116 := by
  sail_decode16 (0x6d6a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 116)

private theorem fr_inverse_agrees_117 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 117 := by
  sail_decode16 (0x7d8a#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 117)

private theorem fr_inverse_agrees_118 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 118 := by
  sail_decode16 (0x614d#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 118)

private theorem fr_inverse_agrees_119 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s 119 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.X25519.Invert.RISCV64.instruction
    agrees ((fun i => Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions[i]!) 119)

def kzgFrInverseStarts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem kzgFrInverseDecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts0) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem kzgFrInverseDecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts1) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts2 : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem kzgFrInverseDecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts2) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_37 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_38 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_39 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_40 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_41 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_42 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_43 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_44 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_45 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_46 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_47 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts3 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem kzgFrInverseDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts3) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_48 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_49 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_50 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_51 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_52 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_53 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_54 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_55 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_56 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_57 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_58 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_59 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_60 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_61 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_62 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_63 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts4 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem kzgFrInverseDecodePart4 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts4) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_64 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_65 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_66 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_67 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_68 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_69 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_70 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_71 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_72 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_73 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_74 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_75 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_76 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_77 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_78 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_79 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts5 : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem kzgFrInverseDecodePart5 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts5) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_80 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_81 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_82 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_83 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_84 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_85 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_86 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_87 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_88 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_89 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_90 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_91 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_92 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_93 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_94 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_95 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts6 : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

theorem kzgFrInverseDecodePart6 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts6) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_96 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_97 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_98 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_99 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_100 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_101 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_102 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_103 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_104 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_105 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_106 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_107 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_108 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_109 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_110 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_111 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrInverseStarts7 : List Nat := [112, 113, 114, 115, 116, 117, 118, 119]

theorem kzgFrInverseDecodePart7 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts7) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_112 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_113 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_114 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_115 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_116 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_117 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_118 s profile) (
   agreeCons (P := (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s) (fr_inverse_agrees_119 s profile) (
   (by simp)))))))))) off h

def kzgFrInverseStarts : List Nat := kzgFrInverseStarts0 ++ kzgFrInverseStarts1 ++ kzgFrInverseStarts2 ++ kzgFrInverseStarts3 ++ kzgFrInverseStarts4 ++ kzgFrInverseStarts5 ++ kzgFrInverseStarts6 ++ kzgFrInverseStarts7

theorem kzgFrInverseDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrInverseStarts) : (ChunkImageDecodeAt Crypto.X25519.Invert.RISCV64.instruction Crypto.Kzg.FrInverse.RISCV64.decodeChunk Crypto.Kzg.FrInverse.RISCV64.linkedInstructions) s off := by
  unfold kzgFrInverseStarts at h
  simp only [List.mem_append] at h
  rcases h with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact kzgFrInverseDecodePart0 s profile off h0
  · exact kzgFrInverseDecodePart1 s profile off h1
  · exact kzgFrInverseDecodePart2 s profile off h2
  · exact kzgFrInverseDecodePart3 s profile off h3
  · exact kzgFrInverseDecodePart4 s profile off h4
  · exact kzgFrInverseDecodePart5 s profile off h5
  · exact kzgFrInverseDecodePart6 s profile off h6
  · exact kzgFrInverseDecodePart7 s profile off h7

end Crypto.RISCV64.SailPort
