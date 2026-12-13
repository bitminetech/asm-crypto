import Models.RISCV64SailDecodeChaCha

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
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe1 := by
  sail_decode32 (0x7c0c3b#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe1)

private theorem agrees_e2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe2 := by
  sail_decode32 (0x386a023#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe2)

private theorem agrees_e3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe3 := by
  sail_decode32 (0x1452383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe3)

private theorem agrees_e4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe4 := by
  sail_decode32 (0x7c8cbb#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe4)

private theorem agrees_e5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe5 := by
  sail_decode32 (0x396a223#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe5)

private theorem agrees_e6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe6 := by
  sail_decode32 (0x1852383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe6)

private theorem agrees_e7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe7 := by
  sail_decode32 (0x7d0d3b#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe7)

private theorem agrees_e8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe8 := by
  sail_decode32 (0x3a6a423#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe8)

private theorem agrees_e9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xe9 := by
  sail_decode32 (0x1c52383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xe9)

private theorem agrees_ea (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xea := by
  sail_decode32 (0x7d8dbb#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xea)

private theorem agrees_eb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xeb := by
  sail_decode32 (0x3b6a623#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xeb)

private theorem agrees_ec (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xec := by
  sail_decode32 (0x5a383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xec)

private theorem agrees_ed (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xed := by
  sail_decode32 (0x77073b#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xed)

private theorem agrees_ee (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xee := by
  sail_decode16 (0xda98#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xee)

private theorem agrees_ef (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xef := by
  sail_decode32 (0x62383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xef)

private theorem agrees_f0 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf0 := by
  sail_decode32 (0x7787bb#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf0)

private theorem agrees_f1 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf1 := by
  sail_decode16 (0xdadc#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf1)

private theorem agrees_f2 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf2 := by
  sail_decode32 (0x462383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf2)

private theorem agrees_f3 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf3 := by
  sail_decode32 (0x78083b#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf3)

private theorem agrees_f4 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf4 := by
  sail_decode32 (0x306ac23#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf4)

private theorem agrees_f5 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf5 := by
  sail_decode32 (0x862383#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf5)

private theorem agrees_f6 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf6 := by
  sail_decode32 (0x7888bb#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf6)

private theorem agrees_f7 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf7 := by
  sail_decode32 (0x316ae23#32) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf7)

private theorem agrees_f8 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf8 := by
  sail_decode16 (0x6402#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf8)

private theorem agrees_f9 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xf9 := by
  sail_decode16 (0x64a2#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xf9)

private theorem agrees_fa (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xfa := by
  sail_decode16 (0x6942#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xfa)

private theorem agrees_fb (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xfb := by
  sail_decode16 (0x69e2#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xfb)

private theorem agrees_fc (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xfc := by
  sail_decode16 (0x7a02#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xfc)

private theorem agrees_fd (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xfd := by
  sail_decode16 (0x7aa2#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xfd)

private theorem agrees_fe (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xfe := by
  sail_decode16 (0x7b42#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xfe)

private theorem agrees_ff (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0xff := by
  sail_decode16 (0x7be2#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0xff)

private theorem agrees_100 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x100 := by
  sail_decode16 (0x6c06#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x100)

private theorem agrees_101 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x101 := by
  sail_decode16 (0x6ca6#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x101)

private theorem agrees_102 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x102 := by
  sail_decode16 (0x6d46#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x102)

private theorem agrees_103 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x103 := by
  sail_decode16 (0x6de6#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x103)

private theorem agrees_104 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x104 := by
  sail_decode16 (0x4501#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x104)

private theorem agrees_105 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x105 := by
  sail_decode16 (0x6125#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x105)

private theorem agrees_106 (s : RegisterMachine)
    (profile : DecodeProfile s) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s 0x106 := by
  sail_decode16 (0x8082#16) in s under profile as chachaInstruction
    agrees ((fun idx => Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions[idx]!) 0x106)

def chacha20blockDecodeStarts3 : List Nat := [0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7, 0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff, 0x100, 0x101, 0x102, 0x103, 0x104, 0x105, 0x106]

theorem chacha20blockDecodePart3 (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ chacha20blockDecodeStarts3) : (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_e9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ea s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_eb s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ec s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ed s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ee s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ef s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f0 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f1 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f2 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f3 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f4 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f5 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f6 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f7 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_f9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_fa s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_fb s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_fc s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_fd s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_fe s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_ff s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_100 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_101 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_102 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_103 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_104 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_105 s profile) (
      agreeCons (P := (ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions) s) (agrees_106 s profile) (
      (by simp)))))))))))))))))))))))))))))))))))))))) off h

end Crypto.RISCV64.SailPort
