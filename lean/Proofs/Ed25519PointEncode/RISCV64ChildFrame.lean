import Proofs.Ed25519PointEncode.RISCV64SerialChildren

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg memoryEvent)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace)
open Crypto.Ed25519.PointEncode.ARM64 (slice)

theorem traceKeeps {P : Addr → Prop} {scope : BorrowScope} {s out : CPU} {events : List (List Access)}
    (ran : BorrowedSailTrace P s events out)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (p : Addr) (apart : ¬scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction ran with
  | nil => rfl
  | @step u v op events proof tail ih =>
    exact (ih (fun e h => owned e (List.mem_cons_of_mem _ h))).trans
      (Crypto.Ed25519.FePow.RISCV64.native_frame scope u op (owned _ List.mem_cons_self) p apart)

def afterMultiply (x : Bool) : FieldStage := if x then .multiplyY else .freezeX

set_option maxHeartbeats 2500000 in
theorem FieldTail.afterMultiply {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (aligned : base.toNat % 8 = 0) (x : Bool) (tail : FieldTail c (multiplyStage x) s)
    (ran : BorrowedSailTrace (borrow base c.cpu).protected s events out)
    (result : Crypto.Ed25519.FeMul.RISCV64.Standard.Result (multiplyCaller aligned x tail) out) :
    FieldTail c (afterMultiply x) out := by
  have facts := (multiplyStage x).argumentEffect s
  have ret := result.returnPc.trans tail.enterLink
  have stack := (result.saved 2#5 (by decide)).trans (facts.stack.trans tail.stack)
  have point := (result.saved 9#5 (by decide)).trans (facts.point.trans tail.point)
  have output := (result.saved 8#5 (by decide)).trans (facts.output.trans tail.destination)
  refine ⟨ret.trans ?_, tail.multiply.native ran, tail.freeze.native ran, stack, point, output,
    traceArea ran tail.localStack, fun p h => ran.keepsRead p 1 (tail.inputRead _ h)⟩
  cases x <;> rfl

set_option maxHeartbeats 2500000 in
theorem FieldTail.afterFreezeX {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (aligned : base.toNat % 8 = 0) (tail : FieldTail c (freezeStage true) s)
    (ran : BorrowedSailTrace (borrow base c.cpu).protected s events out)
    (result : Crypto.Ed25519.Freeze.RISCV64.Standard.Result (freezeCaller aligned true tail) out) :
    FieldTail c (freezeStage false) out := by
  have facts := (freezeStage true).argumentEffect s
  exact ⟨result.returnPc.trans tail.enterLink, tail.multiply.native ran, tail.freeze.native ran,
    (result.saved 2#5 (by decide)).trans (facts.stack.trans tail.stack),
    (result.saved 9#5 (by decide)).trans (facts.point.trans tail.point),
    (result.saved 8#5 (by decide)).trans (facts.output.trans tail.destination),
    traceArea ran tail.localStack, fun p h => ran.keepsRead p 1 (tail.inputRead _ h)⟩

theorem FieldTail.afterFreezeY {base : Addr} {c : Invocation base} {s out : CPU}
    (aligned : base.toNat % 8 = 0) (tail : FieldTail c (freezeStage false) s)
    (result : Crypto.Ed25519.Freeze.RISCV64.Standard.Result (freezeCaller aligned false tail) out) :
    FinishTail c out := by
  have facts := (freezeStage false).argumentEffect s
  exact ⟨result.returnPc.trans tail.enterLink, result.status,
    (result.saved 2#5 (by decide)).trans (facts.stack.trans tail.stack),
    (result.saved 8#5 (by decide)).trans (facts.output.trans tail.destination)⟩

theorem multiplyKeeps {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (x : Bool) (tail : FieldTail c (multiplyStage x) s)
    (ran : BorrowedSailTrace (borrow base c.cpu).protected (execute (multiplyStage x).code s) events out)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (Crypto.Ed25519.FeMul.RISCV64.callScope
      (multiplyBase base) (execute (multiplyStage x).code s)) (memoryEvent a))
    (p : Addr) (scratch : ¬(slice (stackRegion c.cpu) 208 64).Contains p)
    (result : ¬(slice (stackRegion c.cpu) (looseOffset x) 32).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  rw [← ((multiplyStage x).argumentEffect s).memory]
  apply traceKeeps ran owned
  change ¬((Crypto.X25519.Add.fieldRegion (Crypto.Ed25519.FeMul.RISCV64.resultAddr
    (execute (multiplyStage x).code s))).Contains p ∨
    (Crypto.Ed25519.FeMul.RISCV64.scratchRegion (execute (multiplyStage x).code s)).Contains p)
  rw [multiplyOutput x tail, multiplyScratch x tail]
  exact fun h => h.elim result scratch

theorem freezeKeeps {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (x : Bool) (tail : FieldTail c (freezeStage x) s)
    (ran : BorrowedSailTrace (borrow base c.cpu).protected (execute (freezeStage x).code s) events out)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (Crypto.Ed25519.Freeze.RISCV64.Standard.callScope
      (freezeBase base) (execute (freezeStage x).code s)) (memoryEvent a))
    (p : Addr) (result : ¬(slice (stackRegion c.cpu) (canonicalOffset x) 32).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  rw [← ((freezeStage x).argumentEffect s).memory]
  apply traceKeeps ran owned
  change ¬(Crypto.X25519.Add.fieldRegion (Crypto.Ed25519.Freeze.RISCV64.Standard.resultAddr
    (execute (freezeStage x).code s))).Contains p
  rwa [freezeDestination x tail]

end Crypto.Ed25519.PointEncode.RISCV64
