import Proofs.BlsKeyValidatePoint.RISCVParserImage

set_option maxRecDepth 22000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard RAMWindow)
open Crypto.BlsFp12Conjugate (slice slice_inside)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic callerBytes)

structure ParserBorrow (base : Addr) (s : CPU) (scope : BorrowScope) : Prop where
  source : ∀ p, (callerInput s).Contains p → scope.shared p
  work : ∀ p, (fullStack s).Contains p → scope.exclusive p
  static : ∀ p, parserStatic base p → scope.shared p
  disjoint : ∀ p, scope.exclusive p → scope.shared p → False

structure ParserCall (base : Addr) (s u : CPU) (scope : BorrowScope) : Prop where
  pc : u.pc = parserBase base
  stack : u.reg 2#5 = s.reg 2#5 - 272#64
  input : u.reg 10#5 = s.reg 10#5
  result : u.reg 11#5 = (pointSlot s).base
  destination : u.reg 18#5 = s.reg 11#5
  link : u.reg 1#5 = base + 38#64
  bytes : callerBytes u = callerBytes s
  memory : BlsG1Uncompress.RISCV64.CallerMemory u
  writable : BlsG1Uncompress.RISCV64.OutputWritable u
  image : BlsG1Uncompress.RISCV64.CallerImage (parserBase base) u
  shared : ∀ p, (BlsG1Uncompress.RISCV64.scope (parserBase base) u).shared p → scope.shared p
  exclusive : ∀ p, (BlsG1Uncompress.RISCV64.scope (parserBase base) u).exclusive p → scope.exclusive p

theorem ParserCall.protected {base : Addr} {s u : CPU} {scope : BorrowScope}
    (call : ParserCall base s u scope) (p : Addr)
    (h : (BlsG1Uncompress.RISCV64.scope (parserBase base) u).protected p) : scope.protected p :=
  h.elim (fun r => Or.inl (call.shared p r)) (fun w => Or.inr (call.exclusive p w))

theorem parser_call_resources {base : Addr} {s t u : CPU} {scope : BorrowScope}
    (h : CallerMemory s) (static : ParserStaticImage base s) (own : ParserBorrow base s scope)
    (launch : ParserEntered base s t) (actual : BorrowAgreement scope.protected t u) :
    ParserCall base s u scope := by
  have register (r : Crypto.RISCV64.Reg) : u.reg r = t.reg r := by
    simp only [Crypto.RISCV64.CPU.reg, actual.registers]
  have sp := (register 2#5).trans launch.stack
  have ip := (register 10#5).trans launch.input
  have op := (register 11#5).trans launch.scratch
  have shared (p : Addr) (hit : (BlsG1Uncompress.RISCV64.scope (parserBase base) u).shared p) :
      scope.shared p := by
    rcases hit with input | static
    · exact own.source p (by simpa only [BlsG1Uncompress.RISCV64.callerInput, callerInput, ip] using input)
    · exact own.static p static
  have exclusive (p : Addr) (hit : (BlsG1Uncompress.RISCV64.scope (parserBase base) u).exclusive p) :
      scope.exclusive p := by
    apply own.work p
    rcases hit with stack | output
    · have fit := (stack_slices sp).2
      change (BlsG1Uncompress.RISCV64.callerStack u).Contains p at stack
      rw [fit] at stack
      exact slice_inside _ 960 1536 (full_stack_valid h) (by change 960+1536 ≤ 2768; decide) (by decide) p stack
    · have fit : BlsG1Uncompress.RISCV64.callerOutput u = pointSlot s := by
        rw [BlsG1Uncompress.RISCV64.callerOutput, op]
        rfl
      change (BlsG1Uncompress.RISCV64.callerOutput u).Contains p at output
      rw [fit] at output
      exact slice_inside _ 2496 144 (full_stack_valid h) (by change 2496+144 ≤ 2768; decide) (by decide) p output
  have cell (p : Addr) (hit : parserStatic base p) : u.mem.cells p = s.mem.cells p :=
    (actual.memory p (.inl (own.static p hit))).symm.trans
      (capture_outside h launch p (fun save => own.disjoint p (own.work p (saved_inside h save)) (own.static p hit)))
  obtain ⟨memory, writable⟩ := parser_launch_memory h launch actual
    (fun p hit => hit.elim (fun r => .inl (own.source p r)) (fun w => .inr (own.work p w)))
  exact ⟨actual.pc.symm.trans launch.pc, sp, ip, op, (register _).trans launch.output,
    (register _).trans launch.link,
    parser_bytes_after_launch h launch actual (fun p hit => .inl (own.source p hit)), memory, writable,
    parser_launch_image static cell (fun p w r => own.disjoint p (exclusive p w) (shared p r)), shared, exclusive⟩

theorem ParserCall.public_pair {base : Addr} {s t u v : CPU} {scopeS scopeT : BorrowScope}
    (left : ParserCall base s u scopeS) (right : ParserCall base t v scopeT) (same : SamePublic s t) :
    SamePublic u v := by
  refine ⟨by rw [left.stack, right.stack, same.stack], by rw [left.input, right.input, same.input], ?_,
    left.link.trans right.link.symm, left.bytes.trans (same.bytes.trans right.bytes.symm)⟩
  rw [left.result, right.result]
  simp only [pointSlot, slice, fullStack, same.stack]

theorem retire_parser_pair {base : Addr} {s t u v : CPU} {scopeS scopeT : BorrowScope}
    (left : ParserCall base s u scopeS) (right : ParserCall base t v scopeT) (same : SamePublic s t)
    (ramS : ∀ p, scopeS.protected p → RAMWindow p 1) (ramT : ∀ p, scopeT.protected p → RAMWindow p 1)
    (envS : MemorySchedule scopeS.protected) (envT : MemorySchedule scopeT.protected)
    (tick : Nat) {mS mT : Machine} (boardS : ScalarBoard mS) (boardT : ScalarBoard mT)
    (startS : StateAgrees mS u) (startT : StateAgrees mT v) :
    ∃ events nS nT outS outT, events.length ≤ BlsG1Uncompress.RISCV64.instructionBound ∧
      NativeRun envS tick mS u events nS outS ∧ NativeRun envT tick mT v events nT outT ∧
      BlsG1Uncompress.RISCV64.SailResult (parserBase base) u (restrictSchedule envS left.protected) tick mS events nS outS ∧
      BlsG1Uncompress.RISCV64.SailResult (parserBase base) v (restrictSchedule envT right.protected) tick mT events nT outT := by
  obtain ⟨events, nS, nT, outS, outT, count, runS, runT⟩ :=
    BlsG1Uncompress.RISCV64.ambient_paired left.pc right.pc (left.public_pair right same) left.memory right.memory
      left.image right.image (fun p h => ramS p (left.protected p h)) (fun p h => ramT p (right.protected p h))
      (restrictSchedule envS left.protected) (restrictSchedule envT right.protected)
      left.writable right.writable tick boardS boardT startS startT
  exact ⟨events, nS, nT, outS, outT, count, NativeRun.of_parser runS.replay, NativeRun.of_parser runT.replay, runS, runT⟩

#print axioms retire_parser_pair

end Crypto.BlsKeyValidatePoint.RISCV64
