import Proofs.KzgCellChallenge.EthLib
import Proofs.KzgCellChallenge.X86Gate

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace Crypto.Kzg.CellChallenge.X86_64.Guard

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg dataAccesses operandAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.Challenge.X86_64 (move_q lea_q)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Qualified (checkOps shortOps)

variable {base : Val} {image : Image}

abbrev Enough.scope (c : Enough image base) := c.body.toInvocation.scope
abbrev Enough.Environment (c : Enough image base) := c.body.Environment

def Enough.Execution (c : Enough image base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ∃ (m : Mem) (eq : KeepsBorrowed c.scope c.body.cpu.mem.read m.read) (tail : List Event),
    LinkedSchedule (prefixFamily base) c.authority env 0 c.cpu c.head {c.body.cpu with mem := m} ∧
    X86_64.Execution (c := c.body) ⟨env, c.head.length, m, eq⟩ tail out ∧ events = c.head ++ tail

structure Enough.Result (c : Enough image base) (out : Cpu) : Prop where
  success : out.regs.get .rax = 0
  sufficient : scratchBytes c.args.commitments.size c.args.entries.size ≤ c.extent
  value : EthLib.Base.ByteOrder.toLE 32 (readLimbs out.mem (c.cpu.regs.get .rdx)).value =
    EthLib.Base.ByteOrder.toLE 32 ((ethLibChallenge c.args.commitments c.args.entries).val * 2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : profilePlatform image out = profilePlatform image c.cpu
  frame : ∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.read p = c.cpu.mem.read p

theorem Enough.result {c : Enough image base} {out : Cpu} (r : X86_64.Result c.body out) :
    c.Result out := by
  have h := c.ready
  refine ⟨r.success, c.sufficient, ?_, ?_, ?_, r.live, fun i => (r.saved i).trans (c.saved i),
    r.platform.trans (profile_platform image c.prefix.1.keeps_platform), ?_⟩
  · rw [← h.result, ← ethLib_bytes]; exact r.value
  · rw [← h.stack, ← h.memory]; exact r.returned
  · rw [← h.stack]; exact r.stack
  · intro p hp hn
    exact (r.frame p hp hn).trans (congrArg (fun mem : Mem => mem.read p) h.memory)

theorem Enough.run (c : Enough image base) (env : c.Environment) :
    ∃ out tail, Trace c.body tail ∧ c.Execution env (c.head ++ tail) out ∧
      (c.head ++ tail).length ≤ 13 + stepBound image c.args ∧ c.Result out ∧
      ∀ e ∈ c.head ++ tail, CallAccess c.scope (eventAccess e) := by
  have rights : c.toEntry.Rights c.scope := ⟨c.body.grants,
    fun i hi => c.body.grants.exec _ (c.text.code i hi).2⟩
  obtain ⟨m, run, eq, access⟩ := c.toEntry.schedule rights env c.prefix.1
  obtain ⟨out, tail, trace, ran, bound, res, footprint⟩ :=
    run_call c.body ⟨env, c.head.length, m, eq⟩
  refine ⟨out, tail, trace, ⟨m, eq, tail, run, ran, rfl⟩, ?_, result (c := c) res, ?_⟩
  · rw [List.length_append, c.prefix.2]
    exact Nat.add_le_add_left bound _
  · intro e he
    exact (List.mem_append.mp he).elim (access e) (footprint e)

structure Public (a b : Entry base) : Prop where
  result : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  request : a.request.base = b.request.base
  scratch : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  extent : a.extent = b.extent
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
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

theorem Public.enough {a b : Enough image base} (h : Public a.toEntry b.toEntry) :
    SamePublic a.body.toInvocation b.body.toInvocation := by
  have x := a.ready
  have y := b.ready
  refine ⟨x.result.trans (h.result.trans y.result.symm), h.request,
    x.work.trans ((congrArg (· + 8#64) h.scratch).trans y.work.symm),
    x.stack.trans (h.stack.trans y.stack.symm), ?_, h.commitments, h.entries, h.table,
    h.commitmentIndices, h.cellIndices, h.cells, h.proofs, h.pointers⟩
  change (guarded a.cpu).mem.readSize .q ((guarded a.cpu).regs.get .rsp) =
    (guarded b.cpu).mem.readSize .q ((guarded b.cpu).regs.get .rsp)
  rw [x.memory, y.memory, x.stack, y.stack, h.link]

private theorem check_public {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (request : s.regs.get .rdi = t.regs.get .rdi)
    (scratch : s.regs.get .rsi = t.regs.get .rsi) : eventsFor checkOps s = eventsFor checkOps t := by
  simp only [checkOps, eventsFor]
  simp (disch := first | exact sl | exact tl | rfl | decide) only
    [load_effect, step_imulr, Crypto.Poly1305.X86_64.step_add_operand, Qualified.compare,
     move_q, lea_q, Cpu.setFlags, Cpu.setReg, Cpu.setRip]
  simp (config := {decide := true}) [observes, localAccesses, dataAccesses, operandAccess, loadQ,
    Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne, pc, request, scratch]

theorem Public.head {a b : Entry base} (h : Public a b) : a.head = b.head :=
  check_public a.live b.live (a.pc.trans b.pc.symm)
    (a.requestAddress.trans (h.request.trans b.requestAddress.symm)) h.scratch

theorem Public.short {a b : Short base} (h : Public a.toEntry b.toEntry) : a.events = b.events := by
  rw [Short.events, Short.events, h.head]
  simp only [shortOps, eventsFor]
  rw [Crypto.HMACSHA256.X86_64.set_buffer_status _ a.ready.live,
    Crypto.HMACSHA256.X86_64.set_buffer_status _ b.ready.live]
  simp (config := {decide := true}) [observes, localAccesses, dataAccesses, operandAccess,
    Regs.get_set_ne, a.pc_next, b.pc_next, a.ready.stack, b.ready.stack, h.stack]

#print axioms Enough.run
end Crypto.Kzg.CellChallenge.X86_64.Guard
