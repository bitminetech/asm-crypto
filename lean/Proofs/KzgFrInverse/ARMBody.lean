import Proofs.KzgFrInverse.ARMInitialize
import Proofs.KzgFrInverse.ARMLoop

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Bls (Fr)

def afterRounds (s : State) : State := runRounds 254 (scanResult (initialized s))

def inverseAnswer (s : State) : Nat :=
  encodeValue (Fr.inverse (decodeValue (readLimbs s.mem (s.readReg64 .x1)).value))

structure BodyResult (base : Word) (s t : State) (e : ExponentWords := inverseWords)
    (value : Nat := inverseAnswer s) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t
  exitPC : t.pc = powerBase base + 0xb4#64
  locals : t.sp = powerLocals s
  destination : t.readReg64 .x19 = s.readReg64 .x0
  returnGrants : RoundResources base t e
  frame : ∀ p, 32 ≤ (p - powerLocals s).toNat → t.mem.cells p = (afterInput s).mem.cells p
  result : squareValue t = value

theorem loop_value {base : Word} {s t : State} (completed : LoopResult base s t 254) (raw : Nat)
    (canon : raw < modulus) (copied : copyValue s = raw)
    (started : squareValue s = radix % modulus) :
    squareValue t = encodeValue (Fr.inverse (decodeValue raw)) := by
  have encoded := encode_decodeValue raw canon
  have fold : squareValue t = inverseBits.foldl (updatePower (copyValue s)) (squareValue s) := completed.value
  calc
    squareValue t = inverseBits.foldl (updatePower raw) (radix % modulus) := by rw [fold, copied, started]
    _ = inverseBits.foldl (updatePower (encodeValue (decodeValue raw))) (radix % modulus) :=
      congrArg (fun input => inverseBits.foldl (updatePower input) (radix % modulus)) encoded.symm
    _ = _ := inverse_value (decodeValue raw)

structure ReadyForScan (base : Word) (s t : State) (e : ExponentWords := inverseWords) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t
  resources : RoundResources base t e
  site : t.pc = powerBase base + 0x60#64
  counter : t.readReg64 .x21 = 255#64
  accumulator : squareValue t = radix % modulus
  input : copyValue t = (readLimbs s.mem (s.readReg64 .x1)).value
  stack : t.sp = powerLocals s
  memory : t.mem = writeLimbs (afterInput s).mem (powerLocals s) oneWords
  destination : t.readReg64 .x19 = s.readReg64 .x0

attribute [local irreducible] initialized scanResult runRounds

theorem at_scan {base : Word} {s : State} {e : ExponentWords} (start : InitialGrants s)
    (pc : s.pc = powerBase base) (live : s.status = .Running)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (resources : RoundResources base (initialized s) e)
    (copy : copyValue (initialized s) = (readLimbs s.mem (s.readReg64 .x1)).value) :
    ReadyForScan base s (initialized s) e := by
  rcases initialization_result s start with ⟨atScan, stack, _, counter, dest, _, readyMem⟩
  refine ⟨initialization_path s start pc loaded live, resources, ?_, counter, ?_, copy, stack, readyMem, dest⟩
  · rw [atScan, pc]
  · change (readLimbs (initialized s).mem (initialized s).sp).value = _
    rw [readyMem, stack, written_limbs, one_words_value]

theorem arithmetic_body {base : Word} {s t : State} (start : ReadyForScan base s t)
    (canon : (readLimbs s.mem (s.readReg64 .x1)).value < modulus) :
    BodyResult base s (runRounds 254 (scanResult t)) := by
  obtain ⟨⟨a, scanRun⟩, atSquare, count, frame⟩ := fixed_scan start.site start.resources.powerCode
    start.counter start.resources.exponent start.resources.live
  have loopResources := start.resources.after_control frame
  have finished := loop (scanResult t) 254 (by decide) loopResources atSquare count
  obtain ⟨b, roundPath⟩ := finished.path
  obtain ⟨c, prefixPath⟩ := start.path
  have afterCopy : copyValue (scanResult t) = copyValue t := by
    simp only [copyValue, frame.memory, frame.stack]
  have afterStart : squareValue (scanResult t) = squareValue t := by
    simp only [squareValue, frame.memory, frame.stack]
  refine ⟨⟨(c ++ a) ++ b, (prefixPath.append scanRun).append roundPath⟩, finished.pc,
    finished.stack.trans (frame.stack.trans start.stack), finished.pointer.trans (frame.pointer.trans start.destination),
    finished.resources, ?_, loop_value finished _ canon (afterCopy.trans start.input) (afterStart.trans start.accumulator)⟩
  intro p outside
  have sp : (scanResult t).sp = powerLocals s := frame.stack.trans start.stack
  have apart : 32 ≤ (p - (scanResult t).sp).toNat := by rwa [sp]
  have position := finished.frame p apart
  rw [frame.memory, start.memory, writeLimbs, writeWords_outside _ _ _ _ _ outside] at position
  exact position

theorem initialized_body {base : Word} {s : State} (start : InitialGrants s)
    (pc : s.pc = powerBase base) (live : s.status = .Running)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (resources : RoundResources base (initialized s))
    (canon : (readLimbs s.mem (s.readReg64 .x1)).value < modulus)
    (copy : copyValue (initialized s) = (readLimbs s.mem (s.readReg64 .x1)).value) :
    BodyResult base s (afterRounds s) :=
  arithmetic_body (at_scan start pc live loaded resources copy) canon

end Crypto.Kzg.FrInverse.ARM64
