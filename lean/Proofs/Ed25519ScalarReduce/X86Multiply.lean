import Proofs.Ed25519ScalarReduce.X86Calls
import Proofs.Ed25519ScalarMul.X86Path

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.P256.ModMul.X86_64 (NativeResult pushed_byte)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.LocalReplay (fragment_replay)

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem child_scoped (parent : Authority) (scope : BorrowScope) :
    ScopedAuthority scope (childAuthority parent scope) :=
  ⟨fun _ owned => owned.2, fun _ owned => owned.2, fun _ owned => owned.2⟩

private theorem permits_parent {parent : Authority} {scope : BorrowScope} {s : Cpu} {op : Instr}
    {data} (permissions : PermittedAccesses (childAuthority parent scope) s op data) :
    PermittedAccesses parent s op data := by
  refine ⟨fun p granted => ⟨(permissions.1 p granted).1, (permissions.1 p granted).2.1⟩, ?_⟩
  intro touch present p hit
  obtain ⟨canonical, admitted⟩ := permissions.2 touch present p hit
  refine ⟨canonical, ?_⟩
  cases direction : touch.write <;> simp only [direction, Bool.false_eq_true, if_false, if_true] at admitted ⊢
  all_goals exact admitted.1

theorem widen_linked {base : Val} {parent : Authority} {scope : BorrowScope} {s out : Cpu} {events}
    (run : LinkedRun base (childAuthority parent scope) s events out) : LinkedRun base parent s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched kind seen allowed _ tail =>
    exact .step live fetched kind seen (permits_parent allowed) tail

theorem multiply_body {base : Val} {parent : Authority}
    (c : ScalarMul.X86_64.Invocation (Text.multiply.address base))
    (bounded : c.authority = childAuthority parent (ScalarMul.X86_64.callScope (Text.multiply.address base) c.cpu)) :
    ∃ events answer,
      LinkedRun base parent c.cpu events (execute ScalarMul.X86_64.code c.cpu) ∧
      NativeResult (ScalarMul.X86_64.reordered c.cpu) (execute ScalarMul.X86_64.code c.cpu) answer ∧
      (execute ScalarMul.X86_64.code c.cpu).regs.get .rax = 0 ∧
      events.length = ScalarMul.X86_64.code.length := by
  obtain ⟨answer, computed, ok⟩ := ScalarMul.X86_64.native_result c
  have entry : c.cpu.rip = Text.multiply.address base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay ScalarMul.X86_64.image_checked entry c.code c.codeRights
    (ScalarMul.X86_64.nativeGrants c) computed.live
  have linked := lift_multiply (base := base) path
  rw [bounded] at linked
  exact ⟨events, answer, widen_linked linked, computed, ok, path.event_count⟩

theorem multiply_keeps {base : Val} (c : ScalarMul.X86_64.Invocation base) {out : Cpu} {answer}
    (result : NativeResult (ScalarMul.X86_64.reordered c.cpu) out answer) (p : Val)
    (stack : ¬ (ScalarMul.X86_64.scratchRegion c.cpu).Contains p)
    (output : ¬ (ScalarMul.X86_64.resultRegion c.cpu).Contains p) : out.mem.read p = c.cpu.mem.read p := by
  let s := ScalarMul.X86_64.reordered c.cpu
  have distance : 32 ≤ (p - s.regs.get .rdi).toNat := caller_outside_delta _ c.resultExtent p output
  have stored := writeWords_outside (byteView (pushedMemory s 6)) (s.regs.get .rdi) (Crypto.Kzg.FrMul.X86_64.outputWord answer) 4 p distance
  rw [← result.memory] at stored
  have unchanged : out.mem.read p = (pushedMemory s 6).read p := by
    simpa only [byteView_read] using read8_of_cell p stored
  exact unchanged.trans (pushed_byte s p (caller_outside_delta _ c.scratch.extent p stack))

end Crypto.Ed25519.ScalarReduce.X86_64
