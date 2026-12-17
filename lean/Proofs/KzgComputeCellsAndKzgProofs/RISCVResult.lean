import Proofs.KzgComputeCellsAndKzgProofs.RISCVHistory
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st otherSetup : TrustedSetup}

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Reg)

variable {base : Addr} {s u v out : CPU} {size k off : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}

def answer (u : CPU) (s : CPU) (size : Nat) :=
  (u.reg 10#5,if u.reg 10#5 = 0 then some (ExtendedCells.readCells (buffers s size).output u.mem, Fk20.readProofs (buffers s size).fk.out u.mem) else none)

structure Value (st : TrustedSetup) (c : Invocation rom base s size) (u : CPU) : Prop where
  exactResult : reference size st (blob s) = answer u s size
  failure : u.reg 10#5 ≠ 0 → OutputSame c u

theorem Value.after (v₀ : Value st c u) (same : Preserved c u v) (status : v.reg 10#5 = u.reg 10#5) :
    Value st c v := by
  constructor
  · by_cases fit : required ≤ size
    · rw [v₀.exactResult,answer,answer,status,same.cells,same.proofs fit]
    · have bad : u.reg 10#5 ≠ 0 := by
        have fst := congrArg Prod.fst v₀.exactResult
        rw [small st (blob s) (Nat.lt_of_not_ge fit)] at fst
        exact fun eq => (by decide : (1 : BitVec 64) ≠ 0) (fst.trans eq)
      rw [v₀.exactResult,answer,answer,status,if_neg bad,if_neg bad]
  · intro bad
    exact same.same (v₀.failure (status ▸ bad))

theorem Value.space (v₀ : Value st c u) (fit : required ≤ size) : u.reg 10#5 ≠ 1 := by
  have fst : (reference size st (blob s)).1 = u.reg 10#5 := congrArg Prod.fst v₀.exactResult
  rw [← fst,reference,if_neg (Nat.not_lt.mpr fit)]
  split <;> dsimp only <;> decide

structure Result (st : TrustedSetup) (c : Invocation rom base s size) (out : CPU) : Prop extends Value st c out where
  sufficient : required ≤ size → out.reg 10#5 ≠ 1
  link : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  fixedRegisters : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  unchanged : ∀ p, (scope rom base s size).protected p → ¬(scope rom base s size).exclusive p → out.mem.cells p = s.mem.cells p

structure Restoring (st : TrustedSetup) (c : Invocation rom base s size) (u : CPU) (off : Nat) : Prop where
  intact : Intact c u
  resume : Resume s s u
  pc : u.pc = base + BitVec.ofNat 64 off
  site : off = 108 ∨ off = 140
  value : Value st c u

def Execution (c : Invocation rom base s size) (env : Environment rom base s size) (events : Trace) (out : CPU) :=
  ∃ es f m n u, events = es ++ f ∧ History c env es m u ∧
    SailWrapper env.schedule es.length m u f n out ∧ StateAgrees n out ∧ SystemRegistersAgree env.machine n

structure Done (st : TrustedSetup) (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (events : Trace) (out : CPU) : Prop where
  path : Execution c env events out
  allowed : Allowed rom base s size events
  bound : events.length ≤ k
  result : Result st c out

theorem Done.weaken {j : Nat} (r : Done st c env k es out) (larger : k ≤ j) :
    Done st c env j es out := ⟨r.path,r.allowed,Nat.le_trans r.bound larger,r.result⟩

theorem Restoring.complete (p : Checked c env k es m u)
    (h : Restoring st c u off)
    (r : FinishRun (s := s) (env := env) (start := es.length) (mBit := m) (reversed := u) off f n out) :
    Done st c env (k + 16) (es ++ f) out := by
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      out.mem.cells p = u.mem.cells p := r.cells p hit
  have value := h.value.after (Preserved.of_cells c eq) r.status
  have unchanged (p : Address) (hit : (scope rom base s size).protected p)
      (away : ¬(scope rom base s size).exclusive p) : out.mem.cells p = s.mem.cells p :=
    (eq p hit).trans (h.intact.shared p (hit.resolve_right away))
  have result : Result st c out := by
    refine ⟨value,value.space,r.link,r.stack,r.saved,?_,unchanged⟩
    intro reg member
    refine (r.fixedRegs reg member).trans ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact h.resume.gp
    · exact h.resume.tp
  have final : f.length ≤ 16 := by rw [r.tracePublic];exact (by decide : 15 ≤ 16)
  refine ⟨⟨es,f,m,n,u,rfl,p.path,r.ran,r.alive,p.system.trans r.system⟩,?_,?_,result⟩
  · exact fun e hit => (List.mem_append.mp hit).elim (p.allowed e) (r.accesses e)
  · rw [List.length_append]
    exact Nat.add_le_add p.bound final

theorem Restoring.exit (p : Checked c env k es m u) (h : Restoring st c u off) :
    ∃ events out, Done st c env (k + 16) events out := by
  obtain ⟨f,n,out,run⟩ :=
    h.intact.finish c env es.length h.resume h.site h.pc p.state (env.board.of_system p.system)
  exact ⟨_,_,h.complete p run⟩

#print axioms Restoring.exit

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
