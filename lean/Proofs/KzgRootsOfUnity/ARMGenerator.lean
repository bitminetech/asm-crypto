import Proofs.KzgRootsOfUnity.ARMEnter
import Proofs.KzgFrFromU64.ARMResult

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrFromU64.ARM64 (Invocation call_ready return_frame actual_path serial_result finished)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

structure Generator {base : Word} (borrow : State → BorrowScope) (s t : State) : Prop where
  path : ∃ events, events.length ≤ 240 ∧ LinkedExecution (imageAt base) s events t
  value : (readLimbs t.mem (s.readReg64 .x0)).value = encodeValue generator
  returns : t.pc = s.readReg64 .lr
  abi : ModeledCPUABI s t
  live : t.status = .Running
  frame : ∀ p, ¬(Crypto.Kzg.FrFromU64.ARM64.stackRegion s).Contains p → ¬(Crypto.Kzg.FrFromU64.ARM64.outputRegion s).Contains p →
    t.mem.cells p = s.mem.cells p

set_option maxRecDepth 65536 in
theorem generate {base : Word} {borrow : State → BorrowScope} (c : Invocation (fromU64Base base) borrow)
    (seven : c.cpu.readReg64 .x1 = 7#64) : Generator (base := base) borrow c.cpu (finished c.cpu) := by
  have ready := call_ready c
  obtain ⟨words, stored, reference, returns, active⟩ := ready.multiply
  have frame := return_frame ready words stored
  obtain ⟨entry, mul, last, path⟩ := actual_path c ready returns active frame
  have result := serial_result ready words stored reference active frame
  refine ⟨⟨_, ?_, lift_from_u64 path.linked⟩, ?_, result.returns, result.abi, result.running, ?_⟩
  · simp only [List.length_append, List.length_singleton, path.entry.event_count, path.multiply.event_count,
      path.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
    decide +kernel
  · have expected : Crypto.Kzg.FrFromU64.referenceBytes (c.cpu.readReg64 .x1) =
        toLE 32 (encodeValue generator) := by rw [seven]; decide +kernel
    let actual := (readLimbs (finished c.cpu).mem (c.cpu.readReg64 .x0)).value
    have encoded : toLE 32 actual = toLE 32 (encodeValue generator) :=
      result.bytes.trans expected
    have actual_lt : actual < 256 ^ 32 :=
      (readLimbs (finished c.cpu).mem (c.cpu.readReg64 .x0)).value_lt
    have expected_lt : encodeValue generator < 256 ^ 32 :=
      (Crypto.Kzg.FrInverse.encoded_canonical generator).trans (by decide +kernel)
    have values := congrArg (fun bytes => ofLE bytes) encoded
    simpa only [ofLE_toLE, Nat.mod_eq_of_lt actual_lt, Nat.mod_eq_of_lt expected_lt] using values
  · intro p notStack notOutput
    rw [frame.memory, stored, writeLimbs, writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p notOutput)]
    exact ready.frame p notStack

end Crypto.Kzg.RootsOfUnity.ARM64
