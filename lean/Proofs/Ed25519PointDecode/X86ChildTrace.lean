import Proofs.Ed25519PointDecode.X86PowerTrace
import Proofs.Ed25519PointDecode.X86FieldArguments
import Proofs.Ed25519PointAdd.X86FieldReplay

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.Ed25519.FePow.X86_64 (Call LinkedReplay exponentValue serial_paired run_serial)
open Crypto.X25519.Mul.X86_64 (publicEvents)

inductive ChildTrace (base : Val) : FieldOperation → Cpu → List Event → Prop where
  | mul (c : Crypto.Ed25519.FeMul.X86_64.Standard.Invocation (mulBase base))
      {out : Cpu} {events : List Event}
      (ran : Crypto.Poly1305.X86_64.Replay Crypto.Ed25519.FeMul.X86_64.instructions (mulBase base)
        c.authority c.cpu Crypto.Ed25519.FeMul.X86_64.program events out) : ChildTrace base .mul c.cpu events
  | add {auth : Crypto.Baseline.Authority} {s out : Cpu} {events : List Event}
      (ran : Crypto.Ed25519.Add.X86_64.Replay Crypto.Ed25519.Add.X86_64.instructions
        (addBase base) auth s Crypto.Ed25519.Add.X86_64.program events out) : ChildTrace base .add s events
  | sub {auth : Crypto.Baseline.Authority} {s out : Cpu} {events : List Event}
      (ran : Crypto.X25519.Add.X86_64.Replay Crypto.Ed25519.Sub.X86_64.instructions
        (subBase base) auth s Crypto.Ed25519.Sub.X86_64.program events out) : ChildTrace base .sub s events
  | freeze {auth : Crypto.Baseline.Authority} {s : Cpu} {a b : List Event} (live : s.ms = none)
      (ran : Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := auth) s a b) :
      ChildTrace base .freeze s (a ++ b)
  | pow (call : Call (powBase base)) {events : List Event}
      (ran : LinkedReplay (powBase base) call.auth call.cpu events
        (Crypto.Ed25519.FePow.X86_64.serial (powBase base) call.cpu)) :
      ChildTrace base .pow call.cpu events

structure ChildPublic (op : FieldOperation) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  left : s.regs.get .rdi = t.regs.get .rdi
  right : s.regs.get .rsi = t.regs.get .rsi
  destination : op ≠ .freeze → s.regs.get .rdx = t.regs.get .rdx
  exponent : op = .pow → exponentValue s = exponentValue t

private theorem multiply_observed {image : List (Array UInt8)} {base : Val} {auth : Crypto.Baseline.Authority}
    {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.Poly1305.X86_64.Replay image base auth s ops events t) : events = publicEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ observed _ _ ih => simp [publicEvents, observed, ih]

theorem ChildTrace.paired {base : Val} {op : FieldOperation} {s t : Cpu} {a b : List Event}
    (one : ChildTrace base op s a) (other : ChildTrace base op t b)
    (same : ChildPublic op s t)
    (linkS : op = .pow → s.mem.readSize .q (s.regs.get .rsp) = base + 424#64)
    (linkT : op = .pow → t.mem.readSize .q (t.regs.get .rsp) = base + 424#64) : a = b := by
  cases one with
  | mul c first =>
    cases other with
    | mul d second =>
      rw [multiply_observed first, multiply_observed second]
      exact Crypto.Ed25519.FeMul.X86_64.serial_public_ed
        ⟨same.pc, same.stack, same.right, same.destination (by decide), same.left⟩
        c.live d.live c.actualLeft c.actualRight d.actualLeft d.actualRight
  | add first =>
    cases other with
    | add second =>
      exact Crypto.Ed25519.Add.X86_64.public_trace first second
        ⟨same.pc, same.left, same.right, same.destination (by decide), same.stack⟩
  | sub first =>
    cases other with
    | sub second =>
      exact Crypto.Ed25519.Sub.X86_64.public_trace first second
        ⟨same.pc, same.left, same.right, same.destination (by decide), same.stack⟩
  | freeze live first =>
    cases other with
    | freeze live' second =>
      exact Crypto.Ed25519.Freeze.X86_64.public_trace first second live live'
        ⟨same.pc, fun _ => same.left, same.right, same.stack⟩
  | pow c first =>
    cases other with
    | pow d second =>
      obtain ⟨events, _, left, right⟩ := serial_paired
        (c := c) (d := d) ⟨same.stack, same.left, same.right, same.destination (by decide),
          (linkS rfl).trans (linkT rfl).symm, same.exponent rfl⟩
      have exitS := (run_serial c).pc.trans (linkS rfl)
      have exitT := (run_serial d).pc.trans (linkT rfl)
      exact (power_trace_unique first left (powerReturned_noFetch exitS)).trans
        (power_trace_unique right second (powerReturned_noFetch exitT))

end Crypto.Ed25519.PointDecode.X86_64
