import Proofs.Ed25519PublicKey.X86ReboundSeedInput
import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry caller_granted logicalAuthority seedDescriptor)

private abbrev SHAReplay := Crypto.SHA512Blocks.X86_64.Caller.LinkedReplay
private abbrev SHARoutine := Crypto.SHA512Blocks.X86_64.Caller.Routine

private def shaRoutine : SHARoutine → LinkedRoutine
  | .wrapper => .sha512
  | .init => .shaInit
  | .update => .shaUpdate
  | .final => .shaFinal
  | .blocks => .shaBlocks

theorem expandSHAAddress (windows : Bool) (base : Val) :
    imageBase windows base .sha512 = (base + 1040#64) + hashOffset windows := by
  rw [BitVec.add_assoc]
  cases windows <;> rfl

abbrev routineFetch := Crypto.Ed25519.PublicKey.X86_64.routineFetch

private theorem shaFetch (windows : Bool) (base : Val) (r : SHARoutine) (s : Cpu) :
    routineFetch windows base (shaRoutine r) s =
      Crypto.SHA512Blocks.X86_64.Caller.routineFetch (imageBase windows base .sha512) r s :=
  by cases r <;> rfl

inductive Replay (windows : Bool) (base : Val) (authority : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay windows base authority s [] s
  | step {s out i data events} (routine : LinkedRoutine) :
    routineFetch windows base routine s = some i → LinkedForm s i data →
    PermittedAccesses authority s i data →
    Replay windows base authority (X86.step i s) events out →
    Replay windows base authority s ((s.rip, i, data) :: events) out

theorem Replay.fromLinked {windows base authority s events t}
    (native : LinkedReplay windows base authority s events t) :
    Replay windows base authority s events t := by
  induction native with
  | nil => exact .nil _
  | step region fetch form rights _ ih => exact .step region fetch form rights ih

theorem Replay.toLinked {windows base authority s events t}
    (native : Replay windows base authority s events t) :
    LinkedReplay windows base authority s events t := by
  induction native with
  | nil => exact .nil _
  | step region fetch form rights _ ih => exact .step region fetch form rights ih

theorem Replay.append {windows base authority s t out es fs}
    (first : Replay windows base authority s es t) (next : Replay windows base authority t fs out) :
    Replay windows base authority s (es ++ fs) out := by
  induction first with
  | nil => exact next
  | step r fetch form perm more ih => exact .step r fetch form perm (ih next)

private theorem grantsMonotone {a b : Authority} {s : Cpu} {i : Instr} {accesses : List DataAccess}
    (read : ∀ p, a.readable p → b.readable p) (write : ∀ p, a.writable p → b.writable p)
    (execute : ∀ p, a.executable p → b.executable p) (check : PermittedAccesses a s i accesses) :
    PermittedAccesses b s i accesses := by
  refine ⟨fun p covered => ⟨(check.1 p covered).1, execute p (check.1 p covered).2⟩, ?_⟩
  intro access member p covered
  have h := check.2 access member p covered
  refine ⟨h.1, ?_⟩
  cases mode : access.write
  · exact read p (by simpa only [mode, Bool.false_eq_true, if_false] using h.2)
  · exact write p (by simpa only [mode, if_true] using h.2)

theorem Replay.fromSHA {windows base a b s out events}
    (read : ∀ p, a.readable p → b.readable p)
    (write : ∀ p, a.writable p → b.writable p)
    (execute : ∀ p, a.executable p → b.executable p)
    (path : SHAReplay (imageBase windows base .sha512) a s events out) :
    Replay windows base b s events out := by
  induction path with
  | nil => exact .nil _
  | step r fetch form perm more ih =>
    exact .step (shaRoutine r) ((shaFetch windows base r _).trans fetch) form (grantsMonotone read write execute perm) ih

theorem matchedSHA {windows : Bool} {base : Val} {s t : Cpu} {a b : Vector UInt8 32} {authority : Authority}
    (left : CallerEntry (imageBase windows base .sha512) s (seedDescriptor a) 56 authority)
    (right : CallerEntry (imageBase windows base .sha512) t (seedDescriptor b) 56 authority)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (descriptor : s.regs.get .rdi = t.regs.get .rdi)
    (output : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outA outB, Replay windows base authority s events outA ∧ Replay windows base authority t events outB ∧
      Crypto.SHA512Blocks.X86_64.Caller.Seed.Result s a left outA ∧
      Crypto.SHA512Blocks.X86_64.Caller.Seed.Result t b right outB ∧ events.length ≤ 25000 := by
  obtain ⟨events, sa, sb, ranA, ranB, resultA, resultB, count⟩ :=
    Crypto.SHA512Blocks.X86_64.Caller.Seed.matched left right stack descriptor output
  have ag := caller_granted left
  have bg := caller_granted right
  exact ⟨events, sa, sb, Replay.fromSHA ag.1 ag.2.1 ag.2.2 ranA, Replay.fromSHA bg.1 bg.2.1 bg.2.2 ranB,
    resultA, resultB, count⟩

theorem expandSHA_mapped {windows : Bool} {base : Val} {s t : Cpu}
    {seedA seedB : Vector UInt8 32} {authority : Authority}
    (left : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows s)
      (seedDescriptor seedA) 56 authority)
    (right : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows t)
      (seedDescriptor seedB) 56 authority)
    (preludeA : ExpandPrefixPlacement windows (base + 1040#64) authority s)
    (preludeB : ExpandPrefixPlacement windows (base + 1040#64) authority t)
    (sourceA : ExpandSeedSnapshot s) (sourceB : ExpandSeedSnapshot t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ events outA outB,
      Replay windows base authority (expandSHAEntry windows s) events outA ∧
      Replay windows base authority (expandSHAEntry windows t) events outB ∧
      Crypto.SHA512Blocks.X86_64.Caller.Seed.Result (expandSHAEntry windows s) seedA left outA ∧
      Crypto.SHA512Blocks.X86_64.Caller.Seed.Result (expandSHAEntry windows t) seedB right outB ∧
      events.length ≤ 25000 := by
  have a := expandHashEntry_data preludeA sourceA
  have b := expandHashEntry_data preludeB sourceB
  exact matchedSHA left right
    (a.stack.trans ((congrArg (· - 128#64) stack).trans b.stack.symm))
    (a.descriptor.trans ((congrArg (· - 120#64) stack).trans b.descriptor.symm))
    (a.output.trans (dest.trans b.output.symm))

end Crypto.Ed25519.PublicKey.X86_64.Rebound
