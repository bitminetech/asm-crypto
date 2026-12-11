import Proofs.Ed25519PointEncode.X86ChildReturns

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess ObservedByte)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Ed25519.PointEncode.ARM64 (slice)

theorem NativePath.keepsIn {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (ran : NativePath base auth s events out) {scope : BorrowScope}
    (owns : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (p : Val) (away : ¬scope.exclusive p) : out.mem.read p = s.mem.read p :=
  ran.keeps p (fun e h hit => away ((owns e h).2.1 p hit))

theorem FieldTail.dispatchKeeps {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) (p : Val) (away : ¬(slice (stackRegion c.cpu) 232 8).Contains p) :
    (stage.called s).mem.read p = s.mem.read p := by
  rw [tail.callMemory]
  exact store64_outside _ _ _ _ (caller_outside_delta _ (stackSliceValid c (by decide) (by decide)) p away)

theorem multiplyKeeps {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (x : Bool) (tail : FieldTail c (multiplyStage x) s)
    (ran : NativePath base c.auth ((multiplyStage x).called s) events out)
    (owned : ∀ e ∈ events, CallAccess
      (Crypto.Ed25519.FeMul.X86_64.callScope (multiplyBase base) ((multiplyStage x).called s))
      (ReportedAccess e.1 e.2.1 e.2.2))
    (p : Val) (link : ¬(slice (stackRegion c.cpu) 232 8).Contains p)
    (scratch : ¬(slice (stackRegion c.cpu) 160 72).Contains p)
    (result : ¬(slice (stackRegion c.cpu) (looseOffset x) 32).Contains p) :
    out.mem.read p = s.mem.read p := by
  refine (ran.keepsIn owned p ?_).trans (tail.dispatchKeeps p link)
  change ¬((Crypto.X25519.Add.fieldRegion (Crypto.Ed25519.FeMul.X86_64.resultAddr
    ((multiplyStage x).called s))).Contains p ∨
    (Crypto.Ed25519.FeMul.X86_64.scratchRegion ((multiplyStage x).called s)).Contains p)
  rw [multiplyOutput x tail, multiplyScratch x tail]
  exact fun h => h.elim result scratch

theorem freezeKeeps {base : Val} {c : Invocation base} {s out : Cpu} {events : List Event}
    (x : Bool) (tail : FieldTail c (freezeStage x) s)
    (ran : NativePath base c.auth ((freezeStage x).called s) events out)
    (owned : ∀ e ∈ events, CallAccess
      (Crypto.Ed25519.Freeze.X86_64.Standard.callScope (freezeBase base) ((freezeStage x).called s))
      (ReportedAccess e.1 e.2.1 e.2.2))
    (p : Val) (link : ¬(slice (stackRegion c.cpu) 232 8).Contains p)
    (result : ¬(slice (stackRegion c.cpu) (canonicalOffset x) 32).Contains p) :
    out.mem.read p = s.mem.read p := by
  refine (ran.keepsIn owned p ?_).trans (tail.dispatchKeeps p link)
  change ¬(Crypto.X25519.Add.fieldRegion (Crypto.Ed25519.Freeze.X86_64.resultAddr
    ((freezeStage x).called s))).Contains p
  rwa [freezeDestination x tail]

theorem powerKeeps {base : Val} (c : Invocation base) {out : Cpu} {events : List Event}
    (ran : NativePath base c.auth (powerEntry c.cpu) events out)
    (owned : ∀ e ∈ events, CallAccess
      (Crypto.Ed25519.FePow.X86_64.borrowScope (powerBase base) (powerEntry c.cpu))
      (ReportedAccess e.1 e.2.1 e.2.2))
    (p : Val) (scratch : ¬(slice (stackRegion c.cpu) 0 232).Contains p)
    (result : ¬(slice (stackRegion c.cpu) 240 32).Contains p) :
    out.mem.read p = (powerEntry c.cpu).mem.read p := by
  apply ran.keepsIn owned
  change ¬((Crypto.Ed25519.FePow.X86_64.stackArea (powerEntry c.cpu)).Contains p ∨
    (Crypto.Ed25519.FePow.X86_64.outputArea (powerEntry c.cpu)).Contains p)
  rw [powerStackSlice c, powerOutputSlice c]
  exact fun h => h.elim scratch result

end Crypto.Ed25519.PointEncode.X86_64
