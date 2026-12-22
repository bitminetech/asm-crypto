import Proofs.Secp256k1Verify.ARMKeyGate
import Proofs.Secp256k1Sign.ARMInput

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (orderWords valid)
open Crypto.Kzg.FrFromDigest (digestAt digestWords digestValue digest_words_value reverse_load_word)
open Crypto.Poly1305.ARM64 (addImm)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

inductive Source where | firstHalf | digest | secondHalf

def Source.base : Source → Reg
  | .firstHalf => .x21
  | .digest => .x20
  | .secondHalf => .x15

def loadInput (src : Source) : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset src.base 0),
   .ldp .W64 false .x10 .x9 (.Offset src.base 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def loaded (src : Source) (s : State) : State :=
  let words := digestWords s.mem (s.readReg64 src.base)
  let lower := (s.writeReg64 .x9 words.low).writeReg64 .x10 words.midLow
  let upper := (lower.writeReg64 .x11 words.midHigh).writeReg64 .x12 words.high
  upper.setPC (s.pc + 24#64)

theorem load_effect (src : Source) (s : State) (readable : Reads s.mem (s.readReg64 src.base)) :
    runDecoded (loadInput src) s = loaded src s := by
  have h0 := readable 0
  have h1 := readable 1
  have h2 := readable 2
  have h3 := readable 3
  cases src
  all_goals
    simp (config := {decide := true}) [Source.base, Reg.x15, Reg.x20, Reg.x21, State.readReg64, RegFile.read]
      at h0 h1 h2 h3
    simp (config := {decide := true}) [loadInput, loaded, Source.base, runDecoded, execInstWithSvc,
      execLdp, execDataProc1, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
      Memory.readSized, State.writeReg, State.readReg, State.writeReg64, State.readReg64,
      State.setPC, State.advancePC, RegFile.read, RegFile.write, Reg.x15, Reg.x20, Reg.x21, Reg.x9, Reg.x10,
      Reg.x11, Reg.x12, digestWords, ← reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
    try funext i
    all_goals simp_all

theorem loaded_limbs (src : Source) (s : State) :
    limbs (loaded src s) = digestWords s.mem (s.readReg64 src.base) := by
  simp (config := {decide := true}) [loaded, limbs, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write]

open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def Source.index : Source → BitVec 5
  | .firstHalf => 21
  | .digest => 20
  | .secondHalf => 15

theorem input_public (src : Source) {s t : State} (same : PublicRegisters [src.index] s t)
    (ls : s.status = .Running) (lt : t.status = .Running)
    (a : Reads s.mem (s.readReg64 src.base)) (b : Reads t.mem (t.readReg64 src.base)) :
    decodedEvents (loadInput src) s = decodedEvents (loadInput src) t := by
  let plan := fixedRegisters [src.index] (loadInput src)
  have shape : operations plan = loadInput src := by rfl
  have ok : checkedFlow [src.index] plan = true := by cases src <;> decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have liveS : (runDecoded (operations plan) s).status = .Running := by
    rw [shape, load_effect _ _ a]; exact ls
  have liveT : (runDecoded (operations plan) t).status = .Running := by
    rw [shape, load_effect _ _ b]; exact lt
  have trace := (paired_flow plan same (by simp [noFlags]) ok liveS liveT).1
  rwa [shape] at trace

end Crypto.Secp256k1.Verify.ARM64
