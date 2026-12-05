import Proofs.KzgDomain.RISCVCode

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

private theorem domain_agrees_0 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 0 := by
  sail_decode16 (0x7159#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 0)

private theorem domain_agrees_1 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 1 := by
  sail_decode16 (0xe006#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 1)

private theorem domain_agrees_2 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 2 := by
  sail_decode16 (0xe422#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 2)

private theorem domain_agrees_3 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 3 := by
  sail_decode16 (0xe826#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 3)

private theorem domain_agrees_4 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 4 := by
  sail_decode16 (0xec4a#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 4)

private theorem domain_agrees_5 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 5 := by
  sail_decode16 (0xf04e#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 5)

private theorem domain_agrees_6 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 6 := by
  sail_decode16 (0xf452#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 6)

private theorem domain_agrees_7 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 7 := by
  sail_decode16 (0xf856#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 7)

private theorem domain_agrees_8 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 8 := by
  sail_decode16 (0xfc5a#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 8)

private theorem domain_agrees_9 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 9 := by
  sail_decode16 (0xe0de#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 9)

private theorem domain_agrees_10 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 10 := by
  sail_decode16 (0xe4e2#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 10)

private theorem domain_agrees_11 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 11 := by
  sail_decode16 (0xe8e6#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 11)

private theorem domain_agrees_12 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 12 := by
  sail_decode16 (0xecea#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 12)

private theorem domain_agrees_13 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 13 := by
  sail_decode16 (0xf0ee#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 13)

private theorem domain_agrees_14 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 14 := by
  sail_decode16 (0x84aa#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 14)

private theorem domain_agrees_15 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 15 := by
  sail_decode16 (0x6585#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 15)

private theorem domain_agrees_16 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 16 := by
  sail_decode32 (0x950ff0ef#32) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 16)

private theorem domain_agrees_17 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 17 := by
  sail_decode16 (0x8526#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 17)

private theorem domain_agrees_18 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 18 := by
  sail_decode16 (0x6585#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 18)

private theorem domain_agrees_19 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 19 := by
  sail_decode32 (0x02000613#32) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 19)

private theorem domain_agrees_20 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 20 := by
  sail_decode32 (0xa34ff0ef#32) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 20)

private theorem domain_agrees_21 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 21 := by
  sail_decode16 (0x6082#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 21)

private theorem domain_agrees_22 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 22 := by
  sail_decode16 (0x6422#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 22)

private theorem domain_agrees_23 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 23 := by
  sail_decode16 (0x64c2#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 23)

private theorem domain_agrees_24 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 24 := by
  sail_decode16 (0x6962#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 24)

private theorem domain_agrees_25 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 25 := by
  sail_decode16 (0x7982#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 25)

private theorem domain_agrees_26 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 26 := by
  sail_decode16 (0x7a22#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 26)

private theorem domain_agrees_27 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 27 := by
  sail_decode16 (0x7ac2#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 27)

private theorem domain_agrees_28 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 28 := by
  sail_decode16 (0x7b62#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 28)

private theorem domain_agrees_29 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 29 := by
  sail_decode16 (0x6b86#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 29)

private theorem domain_agrees_30 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 30 := by
  sail_decode16 (0x6c26#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 30)

private theorem domain_agrees_31 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 31 := by
  sail_decode16 (0x6cc6#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 31)

private theorem domain_agrees_32 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 32 := by
  sail_decode16 (0x6d66#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 32)

private theorem domain_agrees_33 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 33 := by
  sail_decode16 (0x7d86#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 33)

private theorem domain_agrees_34 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 34 := by
  sail_decode16 (0x6165#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 34)

private theorem domain_agrees_35 (s : RegisterMachine) (profile : DecodeProfile s) :
    (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s 35 := by
  sail_decode16 (0x8082#16) in s under profile as Crypto.Kzg.Domain.RISCV64.projection
    agrees ((fun i => Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions[i]!) 35)

def kzgDomainStarts : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
theorem kzgDomainDecode (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ kzgDomainStarts) : (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s off := by
  unfold kzgDomainStarts at h
  exact (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_0 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_1 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_2 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_3 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_4 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_5 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_6 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_7 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_8 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_9 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_10 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_11 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_12 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_13 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_14 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_15 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_16 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_17 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_18 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_19 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_20 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_21 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_22 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_23 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_24 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_25 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_26 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_27 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_28 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_29 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_30 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_31 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_32 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_33 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_34 s profile) (
    agreeCons (P := (ChunkImageDecodeAt Crypto.Kzg.Domain.RISCV64.projection Crypto.Kzg.Domain.RISCV64.decodeChunk Crypto.Kzg.Domain.riscvInstructions) s) (domain_agrees_35 s profile) (
    (by simp)))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
