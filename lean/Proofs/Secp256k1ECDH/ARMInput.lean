import Proofs.Secp256k1ECDH.ARMGate
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd (Word Words)
open Crypto.Kzg.FrFromDigest (digestAt digestWords digestValue digest_words_value reverse_load_word)

def loadKey : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x19 0),
   .ldp .W64 false .x10 .x9 (.Offset .x19 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

theorem key_load_bytes : span 15 6 = loadKey := by decide +kernel

def keyLoaded (s : State) : State :=
  let words := digestWords s.mem (s.readReg64 .x19)
  let lower := (s.writeReg64 .x9 words.low).writeReg64 .x10 words.midLow
  let upper := (lower.writeReg64 .x11 words.midHigh).writeReg64 .x12 words.high
  upper.setPC (s.pc + 24#64)

def Reads (m : Memory) (base : Word) :=
  ∀ i : Fin 4, m.canRead (base + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3300000 in
theorem load_key (s : State) (readable : Reads s.mem (s.readReg64 .x19)) :
    runDecoded loadKey s = keyLoaded s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  simp (config := {decide := true}) [Reg.x19, State.readReg64, RegFile.read] at h0 h1 h2 h3
  simp (config := {decide := true}) [loadKey, keyLoaded, runDecoded, execInstWithSvc, execLdp, execDataProc1,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
    RegFile.read, RegFile.write, Reg.x19, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
    digestWords, ← reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
  try funext i
  all_goals simp_all

theorem loaded_limbs (s : State) : limbs (keyLoaded s) = digestWords s.mem (s.readReg64 .x19) := by
  simp (config := {decide := true}) [keyLoaded, limbs, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write]

theorem loaded_key_value (s : State) (readable : Reads s.mem (s.readReg64 .x19)) :
    (limbs (runDecoded loadKey s)).value = digestValue (digestAt s.mem (s.readReg64 .x19)) := by
  rw [load_key s readable, loaded_limbs, digest_words_value]

end Crypto.Secp256k1.ECDH.ARM64
