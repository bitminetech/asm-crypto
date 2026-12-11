import Proofs.Ed25519PointDouble.X86Return

namespace Crypto.Ed25519.PointDouble.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (platformState savedReg)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode (fields WellFormed)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def input (s : Cpu) := pointAt s (inputRegion s).base
def output (s out : Cpu) := pointAt out (outputRegion s).base

structure SerialResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  coordinates : (fields (output c.cpu out)).point = Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point
  valid : WellFormed (output c.cpu out)
  affine : (fromBytes (output c.cpu out)).affine =
    affineDouble (fromBytes (input c.cpu)).affine.1 (fromBytes (input c.cpu)).affine.2
  status : out.regs.get .rax = 0
  running : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  link : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  platform : platformState out = platformState c.cpu
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)

theorem serial_doubling {base : Val} (c : Invocation base) (grants : ScopedAuthority (borrow base c.cpu) c.auth) :
    ∃ out events, NativePath base c.auth c.cpu events out ∧
      events.length ≤ 1498 ∧ SerialResult c out := by
  obtain ⟨endOfCalls⟩ := progress c 14 (by decide) grants
  let s := endOfCalls.cpu
  have endAt := endOfCalls.index
  have back := endOfCalls.returnTail.effect
  obtain ⟨endEvents, endRun, count, _⟩ := returnTrace endOfCalls.returnTail
  have ran := endOfCalls.execution.append endRun
  have advance (i : Cursor) : Advances endOfCalls.history i :=
    let h := endOfCalls.advances i i.isLt
    ⟨h.1, h.2⟩
  have actual := stages_result endOfCalls.history advance
  have lastIndex : (14 : Fin 15) = Fin.last 14 := rfl
  rw [lastIndex, endOfCalls.current, endOfCalls.start, captureValues c, outputValues, endAt.out] at actual
  have final : output c.cpu (returned s) = output c.cpu s := by unfold output pointAt; rw [back.memory]
  have coords : (fields (output c.cpu (returned s))).point =
      Crypto.Ed25519.PublicKey.double (fields (input c.cpu)).point := final.symm ▸ actual
  have proved := layout_result c.inputValid coords
  refine ⟨returned s, _, ran, ?_, ⟨coords, proved.1, proved.2, back.status,
    back.live, back.stack, back.pc, ran.platform, back.saved⟩⟩
  · rw [List.length_append, count]
    have budget14 : budget 14 = 1490 := by decide +kernel
    have compute := endOfCalls.cost
    rw [budget14] at compute
    omega

#print axioms serial_doubling

end Crypto.Ed25519.PointDouble.X86_64
