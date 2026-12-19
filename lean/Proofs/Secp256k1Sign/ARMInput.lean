import Proofs.Secp256k1Sign.ARMTrace
import Proofs.Secp256k1ECDH.ARMInput

namespace Crypto.Secp256k1.Sign.ARM64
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

inductive Source where | key | hash | nonce

def Source.base : Source → Reg
  | .key => .x19
  | .hash => .x20
  | .nonce => .x15

def loadInput (src : Source) : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset src.base 0),
   .ldp .W64 false .x10 .x9 (.Offset src.base 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def pointToV := addImm .x15 .sp 88

theorem key_bytes (os) : span os 13 6 = loadInput .key := by cases os <;> decide +kernel
theorem hash_bytes (os) : span os 34 6 = loadInput .hash := by cases os <;> decide +kernel
theorem draw_bytes (os) : span os 194 7 = [pointToV] ++ loadInput .nonce := by cases os <;> decide +kernel
theorem key_check_bytes (os) : span os 13 18 = loadInput .key ++ gate := by cases os <;> decide +kernel
theorem nonce_input_bytes (os) : span os 194 22 = ([pointToV] ++ loadInput .nonce) ++ nonce := by
  cases os <;> decide +kernel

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
  case key => exact ECDH.ARM64.load_key s readable
  all_goals
    simp (config := {decide := true}) [Source.base, Reg.x15, Reg.x20, State.readReg64, RegFile.read]
      at h0 h1 h2 h3
    simp (config := {decide := true}) [loadInput, loaded, Source.base, runDecoded, execInstWithSvc,
      execLdp, execDataProc1, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
      Memory.readSized, State.writeReg, State.readReg, State.writeReg64, State.readReg64,
      State.setPC, State.advancePC, RegFile.read, RegFile.write, Reg.x15, Reg.x20, Reg.x9, Reg.x10,
      Reg.x11, Reg.x12, digestWords, ← reverse_load_word, h0, h1, h2, h3, BitVec.add_assoc]
    try funext i
    all_goals simp_all

theorem loaded_limbs (src : Source) (s : State) :
    limbs (loaded src s) = digestWords s.mem (s.readReg64 src.base) := by
  simp (config := {decide := true}) [loaded, limbs, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write]

theorem loaded_order (src : Source) (s : State) : loadAt (loaded src s) = loadAt s := by
  simp (config := {decide := true}) [loaded, loadAt, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write]

def pointing (s : State) := (s.writeReg64 .x15 (s.sp + 88#64)).setPC (s.pc + 4#64)

theorem point_effect (s : State) : runDecoded [pointToV] s = pointing s := by
  simp [pointToV, addImm, pointing, runDecoded, execInstWithSvc, execAddSubImm,
    evalAddSub, Crypto.ARM64.Imported.addWithCarry64_add, State.writeReg, State.writeReg64, State.readReg, State.readReg64,
    State.advancePC, State.setPC]

theorem input_operand (os) (s : State) (h : Ready s) (v : Reads s.mem (s.sp + 88#64)) :
    (limbs (runDecoded (span os 194 22) s)).value =
      (operand (digestValue (digestAt s.mem (s.sp + 88#64)))).val := by
  have p : (pointing s).readReg64 Source.nonce.base = s.sp + 88#64 := by
    simp (config := {decide := true}) [pointing, Source.base, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  let t := loaded .nonce (pointing s)
  have n : loadAt t = loadAt s := by
    unfold t
    rw [loaded_order]
    simp (config := {decide := true}) [loadAt, pointing, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  have take := nonce_effect t (by rw [n]; exact h.readable) (by rw [n]; exact h.table)
  rw [nonce_input_bytes, run_append, run_append, point_effect,
    load_effect .nonce _ (by rw [p]; exact v), take.words, safeWords_value, loaded_limbs, p,
    digest_words_value]
  rfl

theorem key_decision (os) (s : State) (h : Ready s) (key : Reads s.mem (s.readReg64 .x19)) :
    let t := runDecoded (span os 13 18) s
    t.pc = s.pc + (if valid (digestValue (digestAt s.mem (s.readReg64 .x19))) then 72#64 else 0x574#64) ∧
    t.readReg64 .x0 = 4#64 ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  let a := loaded .key s
  have n : loadAt a = loadAt s := loaded_order _ _
  have test := test_scalar a (by rw [n]; exact h.readable) (by rw [n]; exact h.table)
  simp only [key_check_bytes, run_append, load_effect .key s key]
  refine ⟨?_, test.status, test.memory, test.stack⟩
  rw [test.pc, loaded_limbs, digest_words_value]
  change s.pc + 24#64 + (if valid (digestValue (digestAt s.mem (s.readReg64 .x19))) then 48#64 else 0x55c#64) = _
  split <;> simp [BitVec.add_assoc]

open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def Source.index : Source → BitVec 5
  | .key => 19
  | .hash => 20
  | .nonce => 15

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

private theorem after_draw (s : State) (h : Ready s) (v : Reads s.mem (s.sp + 88#64)) :
    let t := runDecoded ([pointToV] ++ loadInput .nonce) s
    Ready t ∧ t.pc = s.pc + 28#64 ∧ t.sp = s.sp ∧ loadAt t = loadAt s := by
  have p : (pointing s).readReg64 Source.nonce.base = s.sp + 88#64 := by
    simp (config := {decide := true}) [pointing, Source.base, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  have n : loadAt (loaded .nonce (pointing s)) = loadAt s := by
    rw [loaded_order]
    simp (config := {decide := true}) [loadAt, pointing, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  simp only [run_append, point_effect, load_effect .nonce _ (show Reads (pointing s).mem
    ((pointing s).readReg64 Source.nonce.base) by rw [p]; exact v)]
  refine ⟨⟨h.live, by rw [n]; exact h.readable, by rw [n]; exact h.table⟩, ?_, rfl, n⟩
  change s.pc + 4#64 + 24#64 = _
  rw [BitVec.add_assoc]; rfl

theorem draw_public (os) {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t)
    (v : Reads s.mem (s.sp + 88#64)) (w : Reads t.mem (t.sp + 88#64)) :
    decodedEvents (span os 194 22) s = decodedEvents (span os 194 22) t := by
  obtain ⟨hs, ps, ss, ns⟩ := after_draw s a v
  obtain ⟨ht, pt, st, nt⟩ := after_draw t b w
  have after : PublicRegisters [26] (runDecoded ([pointToV] ++ loadInput .nonce) s)
      (runDecoded ([pointToV] ++ loadInput .nonce) t) := by
    refine ⟨by rw [ps, pt, same.pc], by rw [ss, st, same.stack], ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ns.trans ((same.values 26 (by simp)).trans nt.symm)
  rw [nonce_input_bytes, decodedEvents_append, decodedEvents_append, nonce_public after hs ht]
  have point (u : State) : (pointing u).readReg64 Source.nonce.base = u.sp + 88#64 := by
    simp (config := {decide := true}) [pointing, Source.base, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  have pre : PublicRegisters [Source.nonce.index] (pointing s) (pointing t) := by
    refine ⟨congrArg (· + 4#64) same.pc, same.stack, ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact (point s).trans ((congrArg (· + 88#64) same.stack).trans (point t).symm)
  have front := input_public .nonce pre a.live b.live (by rw [point]; exact v) (by rw [point]; exact w)
  rw [decodedEvents_append, decodedEvents_append, point_effect, point_effect, front]
  simp [decodedEvents, Crypto.ARM64.Imported.instructionObservation, Crypto.ARM64.Imported.dataAccesses,
    pointToV, addImm, execInstWithSvc, execAddSubImm, evalAddSub, State.writeReg, State.writeReg64,
    State.advancePC, same.stack, same.pc]

end Crypto.Secp256k1.Sign.ARM64
