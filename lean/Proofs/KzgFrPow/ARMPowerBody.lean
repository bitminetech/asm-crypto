import Proofs.KzgFrPow.ARMScan
import Proofs.KzgFrInverse.ARMPowerRun

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrInverse (decodeValue encodeValue encode_decodeValue encode_one radix appendBit bitsFromHigh updatePower fold_power)
open Crypto.Kzg.FrInverse.ARM64
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Cryptography.Bls (Fr)

def answer (e : ExponentWords) (s : State) : Nat :=
  encodeValue (Fr.powNat (decodeValue (readLimbs s.mem (s.readReg64 .x1)).value) e.value)

def powerCore (e : ExponentWords) (s : State) : State :=
  let scan := scanFor e 256 s
  let count := rounds e.value 256
  if count = 0 then scan else runRoundsFor e (count - 1) scan

def powerBody (e : ExponentWords) (s : State) : State := powerCore e (initialized s)

structure CoreResult (base : Word) (e : ExponentWords) (s t : State) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) s events t
  present : RoundResources base t e
  pc : t.pc = powerBase base + 0xb4#64
  value : squareValue t = (bitsFromHigh e.value (rounds e.value 256)).foldl (updatePower (copyValue s)) (squareValue s)
  destination : t.readReg64 .x19 = s.readReg64 .x19
  stack : t.sp = s.sp
  frame : AccumulatorFrame s t

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem core_result {base : Word} {e : ExponentWords} {s : State} (r : RoundResources base s e)
    (pc : s.pc = powerBase base + 0x60#64) (count : s.readReg64 .x21 = 255#64) :
    CoreResult base e s (powerCore e s) := by
  let t := scanFor e 256 s
  let n := rounds e.value 256
  have scan : SearchResult base e s t 256 := scan_for e s 255 (by decide) pc r.powerCode r.exponent r.live count
  have available : RoundResources base t e := r.after_control scan.frame
  have initial : squareValue t = squareValue s := by simp only [squareValue, scan.frame.memory, scan.frame.stack]
  have raw : copyValue t = copyValue s := by simp only [copyValue, scan.frame.memory, scan.frame.stack]
  have same : AccumulatorFrame s t := fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) scan.frame.memory
  have location : t.pc = powerBase base + (if n = 0 then 0xb4#64 else 0x7c#64) := scan.location
  by_cases zero : n = 0
  · have out : powerCore e s = t := by
      change (if n = 0 then t else runRoundsFor e (n - 1) t) = _
      rw [if_pos zero]
    rw [out]
    refine ⟨⟨_, scan.path⟩, available, ?_, ?_, scan.frame.pointer, scan.frame.stack, same⟩
    · rw [location, if_pos zero]
    · change squareValue t = (bitsFromHigh e.value n).foldl _ _
      rw [zero, bitsFromHigh, List.foldl_nil]
      exact initial
  · have sum : n - 1 + 1 = n := by omega
    have bound : n ≤ 256 := rounds_le e.value 256
    have next : t.pc = powerBase base + 0x7c#64 := by rw [location, if_neg zero]
    have index : t.readReg64 .x21 = BitVec.ofNat 64 (n - 1) := scan.counter (show 0 < n from Nat.pos_of_ne_zero zero)
    have ran := loop_for t (n - 1) (by omega) available next index
    obtain ⟨events, body⟩ := ran.path
    have out : powerCore e s = runRoundsFor e (n - 1) t := by
      change (if n = 0 then t else runRoundsFor e (n - 1) t) = _
      rw [if_neg zero]
    rw [out]
    refine ⟨⟨_, scan.path.append body⟩, ran.resources, ran.pc, ?_, ran.pointer.trans scan.frame.pointer,
      ran.stack.trans scan.frame.stack, AccumulatorFrame.trans same ran.frame scan.frame.stack⟩
    change squareValue (runRoundsFor e (n - 1) t) = (bitsFromHigh e.value n).foldl _ _
    rw [ran.value, raw, initial, sum]

private theorem core_value {base : Word} {e : ExponentWords} {s t : State} (core : CoreResult base e s t)
    (fits : e.value < 2 ^ 256) (raw : Nat) (canon : raw < modulus) (input : copyValue s = raw)
    (initial : squareValue s = radix % modulus) :
    squareValue t = encodeValue (Fr.powNat (decodeValue raw) e.value) := by
  rw [core.value, input, initial, ← encode_decodeValue raw canon, ← encode_one, ← Fr.powNat_zero (decodeValue raw)]
  rw [fold_power, scanned_bits e.value fits]
  rw [encode_decodeValue raw canon]

theorem body_result {base : Word} {e : ExponentWords} {s : State} (args : PowerInputs base s e)
    (fits : e.value < 2 ^ 256) : BodyResult base s (powerBody e s) e (answer e s) := by
  have prepared := at_scan args.initialization args.pc args.live args.power args.iteration_grants args.copied
  have body := core_result prepared.resources prepared.site prepared.counter
  obtain ⟨initEvents, initPath⟩ := prepared.path
  obtain ⟨roundEvents, roundPath⟩ := body.path
  refine ⟨⟨initEvents ++ roundEvents, initPath.append roundPath⟩, body.pc, body.stack.trans prepared.stack,
    body.destination.trans prepared.destination, body.present, ?_,
    core_value body fits _ args.canonical prepared.input prepared.accumulator⟩
  intro p outside
  have away : 32 ≤ (p - (initialized s).sp).toNat := by rwa [prepared.stack]
  have position := body.frame p away
  rw [prepared.memory, writeLimbs, writeWords_outside _ _ _ _ _ outside] at position
  exact position

def powerSerial (e : ExponentWords) (s : State) := finishedPower (powerBody e s)

theorem serial_result {base : Word} {e : ExponentWords} {s : State} (args : PowerInputs base s e)
    (fits : e.value < 2 ^ 256) : PowerResult base s (powerSerial e s) (answer e s) :=
  finish_power args (body_result args fits)

end Crypto.Kzg.FrPow.ARM64
