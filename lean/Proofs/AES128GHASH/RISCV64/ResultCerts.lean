import Proofs.AES128GHASH.RISCV64.NativeSite

namespace AES128GHASH.RV64

open Crypto.RISCV64.SailPort

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

-- Linked offset 0x24c
private theorem result_accepts_179 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 179 := by
  sail_decode16 (0x871a#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 179)

-- Linked offset 0x24e
private theorem result_accepts_180 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 180 := by
  sail_decode16 (0x879e#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 180)

-- Linked offset 0x250
private theorem result_accepts_181 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 181 := by
  sail_decode16 (0xb5cd#16) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 181)

-- Linked offset 0x252
private theorem result_accepts_182 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 182 := by
  sail_decode32 (0x3875f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 182)

-- Linked offset 0x256
private theorem result_accepts_183 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 183 := by
  sail_decode32 (0x1f50023#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 183)

-- Linked offset 0x25a
private theorem result_accepts_184 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 184 := by
  sail_decode32 (0x3075f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 184)

-- Linked offset 0x25e
private theorem result_accepts_185 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 185 := by
  sail_decode32 (0x1f500a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 185)

-- Linked offset 0x262
private theorem result_accepts_186 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 186 := by
  sail_decode32 (0x2875f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 186)

-- Linked offset 0x266
private theorem result_accepts_187 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 187 := by
  sail_decode32 (0x1f50123#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 187)

-- Linked offset 0x26a
private theorem result_accepts_188 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 188 := by
  sail_decode32 (0x2075f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 188)

-- Linked offset 0x26e
private theorem result_accepts_189 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 189 := by
  sail_decode32 (0x1f501a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 189)

-- Linked offset 0x272
private theorem result_accepts_190 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 190 := by
  sail_decode32 (0x1875f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 190)

-- Linked offset 0x276
private theorem result_accepts_191 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 191 := by
  sail_decode32 (0x1f50223#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 191)

-- Linked offset 0x27a
private theorem result_accepts_192 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 192 := by
  sail_decode32 (0x1075f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 192)

-- Linked offset 0x27e
private theorem result_accepts_193 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 193 := by
  sail_decode32 (0x1f502a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 193)

-- Linked offset 0x282
private theorem result_accepts_194 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 194 := by
  sail_decode32 (0x875f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 194)

-- Linked offset 0x286
private theorem result_accepts_195 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 195 := by
  sail_decode32 (0x1f50323#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 195)

-- Linked offset 0x28a
private theorem result_accepts_196 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 196 := by
  sail_decode32 (0x75f93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 196)

-- Linked offset 0x28e
private theorem result_accepts_197 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 197 := by
  sail_decode32 (0x1f503a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 197)

-- Linked offset 0x292
private theorem result_accepts_198 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 198 := by
  sail_decode32 (0x387df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 198)

-- Linked offset 0x296
private theorem result_accepts_199 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 199 := by
  sail_decode32 (0x1f50423#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 199)

-- Linked offset 0x29a
private theorem result_accepts_200 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 200 := by
  sail_decode32 (0x307df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 200)

-- Linked offset 0x29e
private theorem result_accepts_201 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 201 := by
  sail_decode32 (0x1f504a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 201)

-- Linked offset 0x2a2
private theorem result_accepts_202 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 202 := by
  sail_decode32 (0x287df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 202)

-- Linked offset 0x2a6
private theorem result_accepts_203 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 203 := by
  sail_decode32 (0x1f50523#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 203)

-- Linked offset 0x2aa
private theorem result_accepts_204 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 204 := by
  sail_decode32 (0x207df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 204)

-- Linked offset 0x2ae
private theorem result_accepts_205 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 205 := by
  sail_decode32 (0x1f505a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 205)

-- Linked offset 0x2b2
private theorem result_accepts_206 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 206 := by
  sail_decode32 (0x187df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 206)

-- Linked offset 0x2b6
private theorem result_accepts_207 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 207 := by
  sail_decode32 (0x1f50623#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 207)

-- Linked offset 0x2ba
private theorem result_accepts_208 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 208 := by
  sail_decode32 (0x107df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 208)

-- Linked offset 0x2be
private theorem result_accepts_209 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 209 := by
  sail_decode32 (0x1f506a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 209)

-- Linked offset 0x2c2
private theorem result_accepts_210 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 210 := by
  sail_decode32 (0x87df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 210)

-- Linked offset 0x2c6
private theorem result_accepts_211 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 211 := by
  sail_decode32 (0x1f50723#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 211)

-- Linked offset 0x2ca
private theorem result_accepts_212 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 212 := by
  sail_decode32 (0x7df93#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 212)

-- Linked offset 0x2ce
private theorem result_accepts_213 (m : RegisterMachine) (profile : DecodeProfile m) :
    DecodeAtIndex m 213 := by
  sail_decode32 (0x1f507a3#32) in m under profile as projectGhash
    agrees ((fun j => decodeGhash imageBytes[j]!) 213)

def resultChunkIndexes : List Nat := [179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213]

theorem result_decode_at (m : RegisterMachine) (profile : DecodeProfile m) (i : Nat)
    (member : i ∈ resultChunkIndexes) : DecodeAtIndex m i := by
  simp only [resultChunkIndexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact result_accepts_179 m profile
  · exact result_accepts_180 m profile
  · exact result_accepts_181 m profile
  · exact result_accepts_182 m profile
  · exact result_accepts_183 m profile
  · exact result_accepts_184 m profile
  · exact result_accepts_185 m profile
  · exact result_accepts_186 m profile
  · exact result_accepts_187 m profile
  · exact result_accepts_188 m profile
  · exact result_accepts_189 m profile
  · exact result_accepts_190 m profile
  · exact result_accepts_191 m profile
  · exact result_accepts_192 m profile
  · exact result_accepts_193 m profile
  · exact result_accepts_194 m profile
  · exact result_accepts_195 m profile
  · exact result_accepts_196 m profile
  · exact result_accepts_197 m profile
  · exact result_accepts_198 m profile
  · exact result_accepts_199 m profile
  · exact result_accepts_200 m profile
  · exact result_accepts_201 m profile
  · exact result_accepts_202 m profile
  · exact result_accepts_203 m profile
  · exact result_accepts_204 m profile
  · exact result_accepts_205 m profile
  · exact result_accepts_206 m profile
  · exact result_accepts_207 m profile
  · exact result_accepts_208 m profile
  · exact result_accepts_209 m profile
  · exact result_accepts_210 m profile
  · exact result_accepts_211 m profile
  · exact result_accepts_212 m profile
  · exact result_accepts_213 m profile
  · exact False.elim ‹False›

#print axioms result_decode_at
end AES128GHASH.RV64
