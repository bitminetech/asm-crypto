import Models.KzgFrFromU64Image
import Models.RISCV64SailDecodePoly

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

private theorem fr_from_u64_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 0 := by
  sail_decode16 (0x7175#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 0)

private theorem fr_from_u64_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 1 := by
  sail_decode16 (0xf006#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 1)

private theorem fr_from_u64_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 2 := by
  sail_decode16 (0xf422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 2)

private theorem fr_from_u64_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 3 := by
  sail_decode16 (0xf826#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 3)

private theorem fr_from_u64_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 4 := by
  sail_decode16 (0xfc4a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 4)

private theorem fr_from_u64_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 5 := by
  sail_decode16 (0xe0ce#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 5)

private theorem fr_from_u64_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 6 := by
  sail_decode16 (0xe4d2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 6)

private theorem fr_from_u64_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 7 := by
  sail_decode16 (0xe8d6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 7)

private theorem fr_from_u64_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 8 := by
  sail_decode16 (0xecda#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 8)

private theorem fr_from_u64_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 9 := by
  sail_decode16 (0xf0de#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 9)

private theorem fr_from_u64_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 10 := by
  sail_decode16 (0xf4e2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 10)

private theorem fr_from_u64_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 11 := by
  sail_decode16 (0xf8e6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 11)

private theorem fr_from_u64_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 12 := by
  sail_decode16 (0xfcea#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 12)

private theorem fr_from_u64_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 13 := by
  sail_decode16 (0xe16e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 13)

private theorem fr_from_u64_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 14 := by
  sail_decode16 (0xe02e#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 14)

private theorem fr_from_u64_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 15 := by
  sail_decode16 (0xe402#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 15)

private theorem fr_from_u64_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 16 := by
  sail_decode16 (0xe802#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 16)

private theorem fr_from_u64_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 17 := by
  sail_decode16 (0xec02#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 17)

private theorem fr_from_u64_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 18 := by
  sail_decode16 (0x858a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 18)

private theorem fr_from_u64_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 19 := by
  sail_decode32 (0x4617#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 19)

private theorem fr_from_u64_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 20 := by
  sail_decode32 (0xf5260613#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 20)

private theorem fr_from_u64_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 21 := by
  sail_decode32 (0x4860613#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 21)

private theorem fr_from_u64_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 22 := by
  sail_decode32 (0xb5eff0ef#32) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 22)

private theorem fr_from_u64_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 23 := by
  sail_decode16 (0x7082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 23)

private theorem fr_from_u64_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 24 := by
  sail_decode16 (0x7422#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 24)

private theorem fr_from_u64_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 25 := by
  sail_decode16 (0x74c2#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 25)

private theorem fr_from_u64_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 26 := by
  sail_decode16 (0x7962#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 26)

private theorem fr_from_u64_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 27 := by
  sail_decode16 (0x6986#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 27)

private theorem fr_from_u64_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 28 := by
  sail_decode16 (0x6a26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 28)

private theorem fr_from_u64_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 29 := by
  sail_decode16 (0x6ac6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 29)

private theorem fr_from_u64_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 30 := by
  sail_decode16 (0x6b66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 30)

private theorem fr_from_u64_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 31 := by
  sail_decode16 (0x7b86#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 31)

private theorem fr_from_u64_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 32 := by
  sail_decode16 (0x7c26#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 32)

private theorem fr_from_u64_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 33 := by
  sail_decode16 (0x7cc6#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 33)

private theorem fr_from_u64_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 34 := by
  sail_decode16 (0x7d66#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 34)

private theorem fr_from_u64_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 35 := by
  sail_decode16 (0x6d8a#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 35)

private theorem fr_from_u64_agrees_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 36 := by
  sail_decode16 (0x6149#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 36)

private theorem fr_from_u64_agrees_37 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s 37 := by
  sail_decode16 (0x8082#16) in s under profile as polyInstruction
    agrees ((fun i => Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions[i]!) 37)

def kzgFrFromU64Starts0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem kzgFrFromU64DecodePart0 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromU64Starts0) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_0 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_1 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_2 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_3 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_4 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_5 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_6 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_7 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_8 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_9 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_10 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_11 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_12 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_13 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_14 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_15 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromU64Starts1 : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem kzgFrFromU64DecodePart1 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromU64Starts1) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_16 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_17 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_18 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_19 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_20 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_21 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_22 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_23 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_24 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_25 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_26 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_27 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_28 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_29 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_30 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_31 s profile) (
   (by simp)))))))))))))))))) off h

def kzgFrFromU64Starts2 : List Nat := [32, 33, 34, 35, 36, 37]

theorem kzgFrFromU64DecodePart2 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromU64Starts2) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_32 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_33 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_34 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_35 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_36 s profile) (
   agreeCons (P := (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s) (fr_from_u64_agrees_37 s profile) (
   (by simp)))))))) off h

def kzgFrFromU64Starts : List Nat := kzgFrFromU64Starts0 ++ kzgFrFromU64Starts1 ++ kzgFrFromU64Starts2

theorem kzgFrFromU64Decode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgFrFromU64Starts) : (ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk Crypto.Kzg.FrFromU64.riscvInstructions) s off := by
  unfold kzgFrFromU64Starts at h
  simp only [List.mem_append] at h
  rcases h with ((h0 | h1) | h2)
  · exact kzgFrFromU64DecodePart0 s profile off h0
  · exact kzgFrFromU64DecodePart1 s profile off h1
  · exact kzgFrFromU64DecodePart2 s profile off h2

end Crypto.RISCV64.SailPort
