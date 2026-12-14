import Proofs.KzgCellChallenge.EthLib
import Proofs.KzgCellChallenge.RISCVFull
import Proofs.KzgCellChallenge.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent BorrowAgreement Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {base : Addr} {image : Image}

abbrev Enough.scope (c : Enough image base) := c.body.toInvocation.scope

structure Enough.Environment (c : Enough image base) extends c.toEntry.Environment c.scope where
  placement : c.body.Placement

def Enough.tailEnv {c : Enough image base} (env : c.Environment)
    (m : Machine) (s : CPU) (sys : SystemRegistersAgree env.machine m)
    (state : StateAgrees m s) (eq : BorrowAgreement c.scope.protected c.body.cpu s) :
    c.body.Environment :=
  ⟨env.schedule, env.event, env.permitted, m, env.board.of_system sys,
    c.head.length, s, eq, state, env.placement⟩

def Enough.Execution (c : Enough image base) (env : c.Environment) (events : List (List Access))
    (out : CPU × Machine) : Prop :=
  ∃ (m : Machine) (s : CPU) (sys : SystemRegistersAgree env.machine m)
    (state : StateAgrees m s) (eq : BorrowAgreement c.scope.protected c.body.cpu s) (tail : List (List Access)),
    ScalarRun env.schedule 0 env.machine c.cpu c.head m s ∧
    RISCV64.Execution (tailEnv (c := c) env m s sys state eq) tail out ∧ events = c.head ++ tail

structure Enough.Result (c : Enough image base) (out : CPU) : Prop where
  success : out.reg 10#5 = 0
  sufficient : scratchBytes c.args.commitments.size c.args.entries.size ≤ c.extent
  value : encode (readLimbs out.mem (c.cpu.reg 12#5)) =
    EthLib.Base.ByteOrder.toLE 32 ((ethLibChallenge c.args.commitments c.args.entries).val * 2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p

theorem guarded_reg (s : CPU) (r : Reg) (h : kept r) :
    (guarded s).reg r = s.reg r := by unfold guarded; exact kept_reg _ _ h

theorem Enough.result {c : Enough image base} {out : CPU} (r : RISCV64.Result c.body out) :
    c.Result out := by
  have h := guard_ready c.cpu
  refine ⟨r.success, c.sufficient, ?_, r.pc.trans (guarded_link c.cpu), r.sp.trans h.stack, ?_, ?_, ?_⟩
  · rw [← h.result, ← ethLib_bytes]; exact r.value
  · have all : ∀ i : Fin 13, kept (frameSlot i.val).register := by unfold kept; decide +kernel
    exact fun i => (r.saved i).trans (guarded_reg c.cpu _ (all i))
  · intro x hx
    refine (r.fixed x hx).trans (guarded_reg c.cpu x ?_)
    rcases hx with rfl | rfl <;> unfold kept <;> decide
  · intro p hp hn
    exact (r.frame p hp hn).trans (congrArg (fun mem : Arm64.Memory => mem.cells p) h.memory)

theorem Enough.prefix (c : Enough image base) (env : c.Environment) :
    ∃ m s, ScalarRun env.schedule 0 env.machine c.cpu c.head m s ∧ StateAgrees m s ∧
      SystemRegistersAgree env.machine m ∧ BorrowAgreement c.scope.protected c.body.cpu s ∧
      ∀ e ∈ c.head, ∀ a ∈ e, CallAccess c.scope (memoryEvent a) := by
  apply c.toEntry.replay env.toEnvironment (ops := checkOps)
  change Crypto.Poly1305.RISCV64.Replay prefixBytes base c.cpu checkOps c.head (guarded c.cpu)
  unfold guarded; exact prefix_run c.pc c.code c.grants c.reads

theorem Entry.count (c : Entry base) : c.head.length = 15 :=
  (prefix_run c.pc c.code c.grants c.reads).event_count

set_option maxHeartbeats 800000 in
theorem Enough.run (c : Enough image base) (env : c.Environment) :
    ∃ out tail, Trace c.body tail ∧ c.Execution env (c.head ++ tail) out ∧
      (c.head ++ tail).length ≤ 15 + instructionBound c.args ∧ c.Result out.1 ∧
      ∀ e ∈ c.head ++ tail, ∀ a ∈ e, CallAccess c.scope (memoryEvent a) := by
  obtain ⟨m, s, run, state, sys, eq, access⟩ := c.prefix env
  obtain ⟨out, tail, trace, ran, bound, res, footprint⟩ := run_call c.body (tailEnv (c := c) env m s sys state eq)
  refine ⟨out, tail, trace, ⟨m, s, sys, state, eq, tail, run, ran, rfl⟩, ?_, result (c := c) res, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (Nat.le_of_eq c.toEntry.count) bound
  · intro e he
    exact (List.mem_append.mp he).elim (access e) (footprint e)

structure Public (a b : Entry base) : Prop where
  result : a.cpu.reg 12#5 = b.cpu.reg 12#5
  request : a.request.base = b.request.base
  scratch : a.cpu.reg 11#5 = b.cpu.reg 11#5
  extent : a.extent = b.extent
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5
  commitments : a.args.commitments.size = b.args.commitments.size
  entries : a.args.entries.size = b.args.entries.size
  table : a.request.table = b.request.table
  commitmentIndices : a.request.commitmentIndices = b.request.commitmentIndices
  cellIndices : a.request.cellIndices = b.request.cellIndices
  cells : a.request.cells = b.request.cells
  proofs : a.request.proofs = b.request.proofs
  pointers : a.request.pointers.toList = b.request.pointers.toList

theorem Public.bound {a b : Entry base} (h : Public a b) : a.need = b.need := by
  rw [Entry.need, Entry.need, h.commitments, h.entries]

theorem Public.head {a b : Entry base} (h : Public a b) : a.head = b.head := by
  have args := a.requestAddress.trans (h.request.trans b.requestAddress.symm)
  have scratch := h.scratch
  simp [CPU.reg] at args scratch
  simp (config := {decide := true}) [Entry.head, observations, checkOps, scalar, liftInstruction,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, CPU.advance, CPU.put,
    CPU.reg, Vector.getElem_set, a.pc, b.pc, scratch, args]

theorem Public.short {a b : Short base} (h : Public a.toEntry b.toEntry) : a.events = b.events := by
  have pc (c : Short base) : (execute checkOps c.cpu).pc = base + 50#64 := by
    rw [(guard_effect _).pc, c.threshold, c.headerValue, if_neg (Nat.not_le.mpr c.small), c.pc]
  simp (config := {decide := true}) [Short.events, h.head, observations, shortOps, scalar, liftInstruction,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.advance, CPU.put, pc]

theorem Public.enough {a b : Enough image base} (h : Public a.toEntry b.toEntry) :
    SamePublic a.body.toInvocation b.body.toInvocation := by
  have x := guard_ready a.cpu
  have y := guard_ready b.cpu
  exact ⟨x.result.trans (h.result.trans y.result.symm), h.request,
    x.work.trans ((congrArg (· + 8#64) h.scratch).trans y.work.symm),
    x.stack.trans (h.stack.trans y.stack.symm),
    (guarded_link a.cpu).trans (h.link.trans (guarded_link b.cpu).symm), h.commitments, h.entries, h.table,
    h.commitmentIndices, h.cellIndices, h.cells, h.proofs, h.pointers⟩

#print axioms Enough.run
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
