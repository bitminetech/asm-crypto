import Proofs.X25519.X86NestedReplay
import Proofs.X25519MulStandard.X86Trace

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

theorem CallEffect.same_argument {base : Val} {i : Fin 24} {s t : Cpu}
    (left : CallEffect base i s) (right : CallEffect base i t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (j : Nat) (slot : Slot)
    (there : (argumentsAt i).localSlots[j]? = some slot) :
    (called i s).regs.get (argumentRegister j) = (called i t).regs.get (argumentRegister j) := by
  rw [left.pointers j slot there, right.pointers j slot there, stack]

theorem CallEffect.same_stack {base : Val} {i : Fin 24} {s t : Cpu}
    (left : CallEffect base i s) (right : CallEffect base i t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    (called i s).regs.get .rsp = (called i t).regs.get .rsp := by rw [left.stack, right.stack, stack]

private theorem span_at_slot {base : Val} {i : Fin 24} {s : Cpu} (call : CallEffect base i s)
    (j : Nat) (slot : Slot) (present : (argumentsAt i).localSlots[j]? = some slot) :
    Crypto.X25519.Mul.Standard.X86_64.SpanOutside ((called i s).regs.get (argumentRegister j))
      (Crypto.X25519.Mul.Standard.X86_64.stackBase (called i s)) := by
  rw [call.pointers j slot present, stack_address call]
  exact stack_inputs _ slot

set_option maxRecDepth 8192 in
theorem work_trace_agrees {base : Val} {a b : Authority} {i : Fin 24} {job : Work}
    {s t outS outT : Cpu} {xs ys : List Event}
    (left : WorkResult base i job s outS) (right : WorkResult base i job t outT)
    (one : WorkReplay base a job (called i s) xs outS) (two : WorkReplay base b job (called i t) ys outT)
    (plan : argumentsAt i = workArguments job) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    xs = ys := by
  have pc := left.call.nativePC.trans right.call.nativePC.symm
  have sp := left.call.same_stack right.call stack
  have ptr (j : Nat) (slot : Slot) (hit : (argumentsAt i).localSlots[j]? = some slot) :=
    left.call.same_argument right.call stack j slot hit
  cases job with
  | add dst l r =>
    have dest := ptr 2 dst (by rw [plan]; rfl)
    have lhs := ptr 0 l (by rw [plan]; rfl)
    have rhs := ptr 1 r (by rw [plan]; rfl)
    exact Crypto.Ed25519.Add.X86_64.public_trace one two ⟨pc, lhs, rhs, dest, sp⟩
  | sub dst l r =>
    have dest := ptr 2 dst (by rw [plan]; rfl)
    have lhs := ptr 0 l (by rw [plan]; rfl)
    have rhs := ptr 1 r (by rw [plan]; rfl)
    exact Crypto.Ed25519.Sub.X86_64.public_trace one two ⟨pc, lhs, rhs, dest, sp⟩
  | scale dst l =>
    have dest := ptr 1 dst (by rw [plan]; rfl)
    have src := ptr 0 l (by rw [plan]; rfl)
    exact Crypto.X25519.MulA24.X86_64.public_trace one two ⟨pc, src, dest, sp⟩
  | mul dst l r =>
    have haveDst : (argumentsAt i).localSlots[2]? = some dst := by rw [plan]; rfl
    have haveLeft : (argumentsAt i).localSlots[0]? = some l := by rw [plan]; rfl
    have haveRight : (argumentsAt i).localSlots[1]? = some r := by rw [plan]; rfl
    exact Crypto.X25519.Mul.Standard.X86_64.public_trace one two
      ⟨pc, sp, ptr 1 r haveRight, ptr 0 l haveLeft, ptr 2 dst haveDst⟩ left.call.live right.call.live
      (span_at_slot left.call 1 r haveRight) (span_at_slot left.call 0 l haveLeft)
      (span_at_slot right.call 1 r haveRight) (span_at_slot right.call 0 l haveLeft)

private theorem poly_end {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.Poly1305.X86_64.Replay bytes base a s ops events out) :
    Crypto.ChaCha20.X86_64.execute ops s = out := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
theorem swaps_trace_agree {base : Val} {a b : Authority} {i : Fin 24} {l r : Slot} {swapA swapB : Bool}
    {s t outS outT : Cpu} {xs ys : List Event}
    (left : SwapCall base i l r swapA s outS) (right : SwapCall base i l r swapB t outT)
    (one : Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions (swapAddress base) a
      (called i s) Crypto.X25519Cswap.X86_64.code xs outS)
    (two : Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions (swapAddress base) b
      (called i t) Crypto.X25519Cswap.X86_64.code ys outT)
    (plan : argumentsAt i = ⟨.cswap, [l, r], true⟩) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    xs = ys := by
  have pc := left.setup.nativePC.trans right.setup.nativePC.symm
  have args : Crypto.AES128CTR.X86_64.PublicRegisters [.rdi, .rsi, .rsp] (called i s) (called i t) := by
    refine ⟨pc, ?_⟩
    intro reg h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact left.setup.same_argument right.setup stack 0 l (by rw [plan]; rfl)
    · exact left.setup.same_argument right.setup stack 1 r (by rw [plan]; rfl)
    · exact left.setup.same_stack right.setup stack
  have runL : Crypto.ChaCha20.X86_64.execute Crypto.X25519Cswap.X86_64.code (called i s) = outS :=
    poly_end one
  have runR : Crypto.ChaCha20.X86_64.execute Crypto.X25519Cswap.X86_64.code (called i t) = outT :=
    poly_end two
  exact Crypto.X25519Cswap.X86_64.public_trace one two args (by rw [runL]; exact left.live) (by rw [runR]; exact right.live)

end Crypto.X25519.Ladder.X86_64
