import Proofs.Ed25519PointDouble.ARM64Return

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointEncode (fields WellFormed)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose platformStraightLine)
open Crypto.Poly1305.ARM64 (modeled_abi_from_saved)

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def input (s : State) := pointAt s (inputRegion s).base
def output (s out : State) := pointAt out (outputRegion s).base

structure SerialResult {base : Word} (c : Invocation base) (out : State) : Prop where
  coordinates : (fields (output c.cpu out)).point = Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point
  valid : WellFormed (output c.cpu out)
  affine : (fromBytes (output c.cpu out)).affine =
    affineDouble (fromBytes (input c.cpu)).affine.1 (fromBytes (input c.cpu)).affine.2
  status : out.readReg64 .x0 = 0
  running : out.status = .Running
  stack : out.sp = c.cpu.sp
  link : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

theorem serial_doubling {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (image base) c.cpu events out ∧
      events.length ≤ 1440 ∧ SerialResult c out := by
  obtain ⟨endOfCalls⟩ := progress c 14 (by decide)
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have back := returnRegisters endAt (endOfCalls.status (by decide))
  obtain ⟨endEvents, endRun, count, _⟩ := returnReplay endAt
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have actual := stages_result endOfCalls.history advance
  have lastIndex : (14 : Fin 15) = Fin.last 14 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, captureValues c, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.2.2.2.2.1]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid coords
  refine ⟨returned s, _, ran, ?_, ⟨coords, proved.1, proved.2, back.2.2.2.1,
    back.2.1, back.2.2.1, back.1, ?_, back.2.2.2.2.2⟩⟩
  · rw [List.length_append, count]
    have budget14 : budget 14 = 1432 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget14] at compute
    omega
  · exact modeled_abi_from_saved (platformCompose endOfCalls.platform
      (platformStraightLine returnCode s (by decide +kernel))) back.2.2.1 back.2.2.2.2.2

#print axioms serial_doubling

end Crypto.Ed25519.PointDouble.ARM64
