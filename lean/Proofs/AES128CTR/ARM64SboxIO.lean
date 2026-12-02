import Proofs.AES128CTR.ARM64SboxLoop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256.ARM64 (decodeChunk)

def sboxLoadCode : List Arm64.Instr :=
  [.ldp .W64 false .x1 .x2 (.Offset .x0 0), .ldp .W64 false .x3 .x4 (.Offset .x0 16),
   .ldp .W64 false .x5 .x6 (.Offset .x0 32), .ldp .W64 false .x7 .x8 (.Offset .x0 48)]

private def storeRegs : Vector Nat 5 := #v[1, 9, 9, 9, 1]
private def storeBases : Vector Arm64.Reg 5 := #v[.sp, .sp, .sp, .sp, .x0]
private def storeOffsets : Vector Nat 5 := #v[0, 64, 128, 192, 0]
private def storeSites : Vector Nat 5 := #v[0x1c, 0x60, 0x128, 0x1e0, 0x5f8]

def sboxStoreCode (site : Fin 5) : List Arm64.Instr :=
  ([0, 1, 2, 3] : List Nat).map fun i =>
    let r := storeRegs.get site + 2 * i
    .stp .W64 (sboxRegister r) (sboxRegister (r + 1))
      (.Offset (storeBases.get site) (BitVec.ofNat 64 (storeOffsets.get site + 16 * i)))

def sboxStoreAddress (site : Fin 5) (s : Arm64.State) : BitVec 64 :=
  if site = 4 then sboxBuffer s else s.sp + BitVec.ofNat 64 (storeOffsets.get site)

def sboxStoreValue (site : Fin 5) (s : Arm64.State) : Planes 64 :=
  if site = 0 ∨ site = 4 then squareInputs s else squareOutputs s

set_option maxRecDepth 4096 in
theorem sbox_data_bound (site : Fin 5) :
    ((sboxInstructions.drop 3).take 4).mapM decodeChunk = some sboxLoadCode ∧
      ((sboxInstructions.drop (storeSites.get site / 4)).take 4).mapM decodeChunk = some (sboxStoreCode site) := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem sbox_load_effect (s : Arm64.State)
    (reads : ∀ i : Fin 8, s.mem.canRead (sboxBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded sboxLoadCode s
    squareInputs out = (fun i => s.mem.read64 (sboxBuffer s + BitVec.ofNat 64 (8 * i.val))) ∧
      sboxBuffer out = sboxBuffer s ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.sp = s.sp ∧ out.pc = s.pc + 16#64 ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have d0 := reads 0; have d1 := reads 1; have d2 := reads 2; have d3 := reads 3
  have d4 := reads 4; have d5 := reads 5; have d6 := reads 6; have d7 := reads 7
  simp (config := {decide := true}) [sboxBuffer, Arm64.Reg.x0] at d0 d1 d2 d3 d4 d5 d6 d7
  constructor
  · funext i
    fin_cases i <;> simp (config := {decide := true}) [sboxLoadCode, runDecoded, squareInputs,
      sboxBuffer, sboxRegister, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned,
      Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
      Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, d0, d1, d2, d3, d4, d5, d6, d7,
      BitVec.add_assoc]
  · simp (config := {decide := true}) [sboxLoadCode, runDecoded, sboxBuffer, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
      Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1,
      Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7,
      Arm64.Reg.x8, Arm64.Reg.lr, d0, d1, d2, d3, d4, d5, d6, d7, BitVec.add_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem sbox_store_effect (site : Fin 5) (s : Arm64.State) (aligned : s.spAligned = true)
    (writes : ∀ i : Fin 8, s.mem.canWrite (sboxStoreAddress site s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (sboxStoreCode site) s
    out.mem = writeWords s.mem (sboxStoreAddress site s) (fun i => sboxStoreValue site s (Fin.ofNat 8 i)) 8 ∧
      squareInputs out = squareInputs s ∧ squareOutputs out = squareOutputs s ∧
      sboxBuffer out = sboxBuffer s ∧ out.status = s.status ∧ out.sp = s.sp ∧ out.pc = s.pc + 16#64 ∧
      out.readReg64 .lr = s.readReg64 .lr := by
  change ((s.sp &&& 15#64) == 0#64) = true at aligned
  have d0 := writes 0; have d1 := writes 1; have d2 := writes 2; have d3 := writes 3
  have d4 := writes 4; have d5 := writes 5; have d6 := writes 6; have d7 := writes 7
  fin_cases site <;>
    simp (config := {decide := true}) [sboxStoreAddress, sboxBuffer, storeOffsets, Vector.get,
      Arm64.Reg.x0, BitVec.add_assoc] at d0 d1 d2 d3 d4 d5 d6 d7
  all_goals
    simp (config := {decide := true}) [sboxStoreCode, sboxStoreAddress, sboxStoreValue, sboxBuffer, storeRegs,
      storeBases, storeOffsets, Vector.get, sboxRegister, runDecoded, squareInputs, squareOutputs,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
      Arm64.Reg.x0, writeWords, d0, d1, d2, d3, d4, d5, d6, d7, aligned, BitVec.add_assoc]
  all_goals exact ⟨rfl, rfl⟩

end Crypto.AES128CTR.ARM64
