import Proofs.RISCV64.Generated.SailHMACSHA256EntryDecode
import Proofs.RISCV64.Generated.SailHMACSHA256KeyDecode
import Proofs.RISCV64.Generated.SailHMACSHA256FinishDecode
import Proofs.RISCV64.SailControlFlow
namespace Crypto.RISCV64.SailPort
open LeanRV64D
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem extra_entry_44 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 44 := by
  sail_decode16 (0x0109#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 44 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_48 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 48 := by
  sail_decode16 (0x0600#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 48 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_52 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 52 := by
  sail_decode16 (0x0e72#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 52 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 60 := by
  sail_decode16 (0x0c62#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 60 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_88 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 88 := by
  sail_decode16 (0x0109#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 88 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_100 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 100 := by
  sail_decode16 (0x00d8#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 100 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_104 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 104 := by
  sail_decode16 (0x8d9e#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 104 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_122 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 122 := by
  sail_decode16 (0x636e#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 122 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_126 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 126 := by
  sail_decode16 (0x0209#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 126 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_136 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 136 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 136 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_146 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 146 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 146 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_156 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 156 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 156 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_166 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 166 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 166 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_176 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 176 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 176 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_186 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 186 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 186 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_196 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 196 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 196 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_206 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 206 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 206 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_210 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 210 := by
  sail_decode16 (0x0089#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 210 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_216 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 216 := by
  sail_decode16 (0x0609#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 216 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_230 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 230 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 230 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_250 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 250 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 250 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_entry_262 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 262 := by
  sail_decode16 (0x0089#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 262 Crypto.HMACSHA256.RISCV64.entry.image.size)

private theorem extra_key_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 50 := by
  sail_decode16 (0x0209#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 50 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_54 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 54 := by
  sail_decode16 (0x0209#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 54 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_58 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 58 := by
  sail_decode16 (0x0209#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 58 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_62 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 62 := by
  sail_decode16 (0x0209#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 62 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_66 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 66 := by
  sail_decode16 (0x0104#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 66 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_70 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 70 := by
  sail_decode16 (0x0400#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 70 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_74 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 74 := by
  sail_decode16 (0x0262#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 74 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_78 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 78 := by
  sail_decode16 (0x0084#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 78 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_96 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 96 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 96 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_key_116 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 116 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 116 Crypto.HMACSHA256.RISCV64.key.image.size)

private theorem extra_finish_36 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 36 := by
  sail_decode32 (0x029389ef#32) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 36 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_40 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 40 := by
  sail_decode16 (0x0780#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 40 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_50 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 50 := by
  sail_decode16 (0x0600#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 50 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_56 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 56 := by
  sail_decode16 (0x0171#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 56 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_60 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 60 := by
  sail_decode16 (0x171e#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 60 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_66 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 66 := by
  sail_decode16 (0x717e#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 66 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_82 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 82 := by
  sail_decode16 (0x0181#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 82 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_94 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 94 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 94 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_98 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 98 := by
  sail_decode16 (0x0084#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 98 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_106 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 106 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 106 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_110 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 110 := by
  sail_decode16 (0x0104#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 110 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_118 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 118 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 118 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_122 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 122 := by
  sail_decode16 (0x0184#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 122 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_130 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 130 := by
  sail_decode16 (0x01fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 130 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_134 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 134 := by
  sail_decode16 (0x0204#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 134 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_142 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 142 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 142 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_146 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 146 := by
  sail_decode16 (0x0284#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 146 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_154 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 154 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 154 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_158 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 158 := by
  sail_decode16 (0x0304#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 158 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_166 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 166 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 166 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_170 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 170 := by
  sail_decode16 (0x0384#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 170 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem extra_finish_178 (s : RegisterMachine) (profile : DecodeProfile s) :
    HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 178 := by
  sail_decode16 (0x03fe#16) in s under profile as hmacInstruction
    agrees (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 178 Crypto.HMACSHA256.RISCV64.finish.image.size)

private theorem certifyCons {P : Nat → Prop} {start : Nat} {rest : List Nat}
    (h : P start) (later : ∀ off ∈ rest, P off) : ∀ off ∈ start :: rest, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | remaining
  · exact h
  · exact later off remaining

def entryExtraOffsets : List Nat := [44, 48, 52, 60, 88, 100, 104, 122, 126, 136, 146, 156, 166, 176, 186, 196, 206, 210, 216, 230, 250, 262]

theorem entryExtraDecode (m : RegisterMachine) (profile : DecodeProfile m) :
    ∀ off ∈ entryExtraOffsets, HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.entry m off := by
  unfold entryExtraOffsets
  apply certifyCons (extra_entry_44 m profile)
  apply certifyCons (extra_entry_48 m profile)
  apply certifyCons (extra_entry_52 m profile)
  apply certifyCons (extra_entry_60 m profile)
  apply certifyCons (extra_entry_88 m profile)
  apply certifyCons (extra_entry_100 m profile)
  apply certifyCons (extra_entry_104 m profile)
  apply certifyCons (extra_entry_122 m profile)
  apply certifyCons (extra_entry_126 m profile)
  apply certifyCons (extra_entry_136 m profile)
  apply certifyCons (extra_entry_146 m profile)
  apply certifyCons (extra_entry_156 m profile)
  apply certifyCons (extra_entry_166 m profile)
  apply certifyCons (extra_entry_176 m profile)
  apply certifyCons (extra_entry_186 m profile)
  apply certifyCons (extra_entry_196 m profile)
  apply certifyCons (extra_entry_206 m profile)
  apply certifyCons (extra_entry_210 m profile)
  apply certifyCons (extra_entry_216 m profile)
  apply certifyCons (extra_entry_230 m profile)
  apply certifyCons (extra_entry_250 m profile)
  apply certifyCons (extra_entry_262 m profile)
  simp

def keyExtraOffsets : List Nat := [50, 54, 58, 62, 66, 70, 74, 78, 96, 116]

theorem keyExtraDecode (m : RegisterMachine) (profile : DecodeProfile m) :
    ∀ off ∈ keyExtraOffsets, HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.key m off := by
  unfold keyExtraOffsets
  apply certifyCons (extra_key_50 m profile)
  apply certifyCons (extra_key_54 m profile)
  apply certifyCons (extra_key_58 m profile)
  apply certifyCons (extra_key_62 m profile)
  apply certifyCons (extra_key_66 m profile)
  apply certifyCons (extra_key_70 m profile)
  apply certifyCons (extra_key_74 m profile)
  apply certifyCons (extra_key_78 m profile)
  apply certifyCons (extra_key_96 m profile)
  apply certifyCons (extra_key_116 m profile)
  simp

def finishExtraOffsets : List Nat := [36, 40, 50, 56, 60, 66, 82, 94, 98, 106, 110, 118, 122, 130, 134, 142, 146, 154, 158, 166, 170, 178]

theorem finishExtraDecode (m : RegisterMachine) (profile : DecodeProfile m) :
    ∀ off ∈ finishExtraOffsets, HMACImageDecodeAt Crypto.HMACSHA256.RISCV64.finish m off := by
  unfold finishExtraOffsets
  apply certifyCons (extra_finish_36 m profile)
  apply certifyCons (extra_finish_40 m profile)
  apply certifyCons (extra_finish_50 m profile)
  apply certifyCons (extra_finish_56 m profile)
  apply certifyCons (extra_finish_60 m profile)
  apply certifyCons (extra_finish_66 m profile)
  apply certifyCons (extra_finish_82 m profile)
  apply certifyCons (extra_finish_94 m profile)
  apply certifyCons (extra_finish_98 m profile)
  apply certifyCons (extra_finish_106 m profile)
  apply certifyCons (extra_finish_110 m profile)
  apply certifyCons (extra_finish_118 m profile)
  apply certifyCons (extra_finish_122 m profile)
  apply certifyCons (extra_finish_130 m profile)
  apply certifyCons (extra_finish_134 m profile)
  apply certifyCons (extra_finish_142 m profile)
  apply certifyCons (extra_finish_146 m profile)
  apply certifyCons (extra_finish_154 m profile)
  apply certifyCons (extra_finish_158 m profile)
  apply certifyCons (extra_finish_166 m profile)
  apply certifyCons (extra_finish_170 m profile)
  apply certifyCons (extra_finish_178 m profile)
  simp

end Crypto.RISCV64.SailPort

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

inductive HMACBody : Routine → Prop where
  | entry : HMACBody entry
  | key : HMACBody key
  | finish : HMACBody finish

def acceptedOffsets (r : Routine) : List Nat :=
  (List.range r.image.size).filter fun off => (decodeAt r off).isSome

def packedWidth (r : Routine) (off : Nat) : Nat :=
  let half := r.image[off+1]!.toBitVec ++ r.image[off]!.toBitVec
  if half.setWidth 2 = 3#2 then 4 else 2

private def StaticOperands (op : Op) : Prop :=
  match op with
  | .scalar ref => validOperands ref.op = true
  | .jal d imm => d ≠ 0 ∧ imm.toNat % 2 = 0
  | _ => True

private instance (op : Op) : Decidable (StaticOperands op) := by
  cases op <;> unfold StaticOperands <;> infer_instance

private def metadataOK (r : Routine) (off : Nat) : Bool :=
  match decodeAt r off with
  | none => false
  | some op => decide (decodeAtBound r off r.image.size = some op ∧
      op.width = packedWidth r off ∧ StaticOperands op)

private theorem metadata_checked {r : Routine} (body : HMACBody r) :
    (acceptedOffsets r).all (metadataOK r) = true := by
  cases body <;> decide +kernel

theorem accepted_mem {r : Routine} {off : Nat} {op : Op}
    (inside : off < r.image.size) (legacy : decodeAt r off = some op) :
    off ∈ acceptedOffsets r := by
  simp [acceptedOffsets, inside, legacy]

theorem runtime_width {m : RegisterMachine} {r : Routine} {off bytes : Nat} {ast : instruction}
    (decode : decodeResult m (fun idx => r.image[idx]!.toBitVec) off r.image.size =
      some (bytes, .ok ast m)) : bytes = packedWidth r off := by
  by_cases inside : off % 2 = 0 ∧ off + 2 ≤ r.image.size
  · by_cases tag : (r.image[off+1]!.toBitVec ++ r.image[off]!.toBitVec).setWidth 2 = 3#2
    · by_cases full : off + 4 ≤ r.image.size
      · have width : 4 = bytes := by
          simpa [decodeResult, inside, tag, full] using congrArg (Option.map Prod.fst) decode
        simpa [packedWidth, tag] using width.symm
      · simp [decodeResult, inside, tag, full] at decode
    · have width : 2 = bytes := by
        simpa [decodeResult, inside, tag] using congrArg (Option.map Prod.fst) decode
      simpa [packedWidth, tag] using width.symm
  · simp [decodeResult, inside] at decode

private theorem entry_accepted_complete :
    (acceptedOffsets entry).all
      (fun off => (checkedHMACSHA256EntryStarts ++ Crypto.RISCV64.SailPort.entryExtraOffsets).contains off) =
      true := by decide +kernel

private theorem key_accepted_complete :
    (acceptedOffsets key).all
      (fun off => (checkedHMACSHA256KeyStarts ++ Crypto.RISCV64.SailPort.keyExtraOffsets).contains off) =
      true := by decide +kernel

private theorem finish_accepted_complete :
    (acceptedOffsets finish).all
      (fun off => (checkedHMACSHA256FinishStarts ++ Crypto.RISCV64.SailPort.finishExtraOffsets).contains off) =
      true := by decide +kernel

private theorem certificate_at_accepted {r : Routine} (body : HMACBody r)
    (m : RegisterMachine) (profile : DecodeProfile m) (off : Nat)
    (valid : off ∈ acceptedOffsets r) : HMACImageDecodeAt r m off := by
  cases body
  case entry =>
    have literal := List.all_eq_true.mp entry_accepted_complete off valid
    rcases List.mem_append.mp (List.contains_iff_mem.mp literal) with start | extra
    · exact hmacsha256entryDecodeAtStarts m profile off start
    · exact Crypto.RISCV64.SailPort.entryExtraDecode m profile off extra
  case key =>
    have literal := List.all_eq_true.mp key_accepted_complete off valid
    rcases List.mem_append.mp (List.contains_iff_mem.mp literal) with start | extra
    · exact hmacsha256keyDecodeAtStarts m profile off start
    · exact Crypto.RISCV64.SailPort.keyExtraDecode m profile off extra
  case finish =>
    have literal := List.all_eq_true.mp finish_accepted_complete off valid
    rcases List.mem_append.mp (List.contains_iff_mem.mp literal) with start | extra
    · exact hmacsha256finishDecodeAtStarts m profile off start
    · exact Crypto.RISCV64.SailPort.finishExtraDecode m profile off extra


/-- The accepted legacy offsets are a finite superset of the instruction
starts. Even valid decodes into halfwords of adjacent words are checked against
the real Sail decoder rather than assumed unreachable. -/
theorem certified_hmac_decode {r : Routine} (body : HMACBody r) {off : Nat} {op : Op}
    (inside : off < r.image.size) (legacy : decodeAt r off = some op)
    (m : RegisterMachine) (profile : DecodeProfile m) :
    ∃ bytes ast, op.width = bytes ∧ 2 ≤ bytes ∧
      decodeResult m (fun idx => r.image[idx]!.toBitVec) off r.image.size =
        some (bytes, .ok ast m) ∧ hmacInstruction (bytes, ast) = some op ∧
      (∀ reference, op = .scalar reference → validOperands reference.op = true) ∧
      (∀ dst disp, op = .jal dst disp → dst ≠ 0 ∧ disp.toNat % 2 = 0) := by
  have member := accepted_mem inside legacy
  have fields := List.all_eq_true.mp (metadata_checked body) off member
  simp only [metadataOK, legacy, decide_eq_true_eq] at fields
  obtain ⟨bytes, ast, old, decoded, projected, bridge⟩ := certificate_at_accepted body m profile off member
  rw [fields.1] at bridge
  cases Option.some.inj bridge
  have len := runtime_width decoded
  have size : 2 ≤ bytes := by
    rw [len]
    simp only [packedWidth]
    split <;> decide
  refine ⟨bytes, ast, fields.2.1.trans len.symm, size, decoded, projected, ?_, ?_⟩
  · intro reference shape
    rw [shape] at fields
    exact fields.2.2
  · intro dst disp shape
    rw [shape] at fields
    exact fields.2.2

end Crypto.HMACSHA256.RISCV64
