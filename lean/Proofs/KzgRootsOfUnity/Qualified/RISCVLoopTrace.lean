import Proofs.KzgRootsOfUnity.Qualified.RISCVIteration
import Proofs.KzgFrMul.RISCVTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64 (pc_advance)

private theorem fetch_only {code : List Op} {s t : CPU} (pc : s.pc = t.pc)
    (head : ∀ op ∈ code, ∀ u, op.accesses u = [.fetch u.pc op.width])
    (linear : ∀ op ∈ code.dropLast, op.linear = true) :
    observations code s = observations code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    cases tail with
    | nil => simp only [observations, head i List.mem_cons_self, pc]
    | cons j rest =>
      have held : i ∈ (i :: j :: rest).dropLast := by simp
      have same : (i.step s).pc = (i.step t).pc := by
        rw [i.linear_pc (linear i held), i.linear_pc (linear i held), pc]
      have data := ih same (fun op h => head op (List.mem_cons_of_mem _ h)) (fun op h =>
        linear op (by simpa using List.mem_cons_of_mem i h))
      simp only [observations, head i List.mem_cons_self, pc]
      exact congrArg _ data

theorem guard_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [guard] s = observations [guard] t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem argument_events_public {s t : CPU} (pc : s.pc = t.pc) :
    observations (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) s =
      observations (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) t := by
  apply fetch_only pc
  · intro op h u
    simp only [loopArguments, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · decide +kernel

theorem latch_events_public {s t : CPU} (pc : s.pc = t.pc) :
    observations advanceIndex s = observations advanceIndex t := by
  apply fetch_only pc
  · intro op h u
    simp only [advanceIndex, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · decide +kernel

theorem iteration_events_public {base : Addr} {s t u v : CPU} {order i : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (left : LoopStart base s u order i) (right : LoopStart base t v order i)
    (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 11#5 = t.reg 11#5)
    (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    iterationEvents u = iterationEvents v := by
  have argsA := product_args left.pc left.index left.orderReg positive more fits
  have argsB := product_args right.pc right.index right.orderReg positive more fits
  have pcA := guard_pc left.pc left.index left.orderReg more.le fits
  have pcB := guard_pc right.pc right.index right.orderReg more.le fits
  have tableSame := left.table.trans (table.trans right.table.symm)
  have stackSame := left.stack.trans ((congrArg (· - 192#64) stack).trans right.stack.symm)
  have codeA := iterate a left positive more fits
  have codeB := iterate b right positive more fits
  have tailPc (w : CPU) (pc : (iterationState w).pc = base + 0xbc#64) :
      (productOutput (calledProduct w)).pc = base + 0xd0#64 := by
    change (afterLatch (productOutput (calledProduct w))).pc = _ at pc
    rw [latch_pc] at pc
    have k := congrArg (· + 20#64) pc
    change (productOutput (calledProduct w)).pc - 20#64 + 20#64 = base + 0xbc#64 + 20#64 at k
    rw [BitVec.sub_add_cancel, BitVec.add_assoc] at k
    exact k
  have mul : Crypto.Poly1305.RISCV64.PublicFlow Crypto.Kzg.FrMul.RISCV64.initialRegisters
      (calledProduct u) (calledProduct v) := by
    refine ⟨argsA.pc.trans argsB.pc.symm, ?_⟩
    intro r held
    simp only [Crypto.Kzg.FrMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · exact argsA.link.trans argsB.link.symm
    · exact argsA.stack.trans (stackSame.trans argsB.stack.symm)
    · exact argsA.previous.trans ((congrArg (fun p => (element p (i - 1)).base) tableSame).trans argsB.previous.symm)
    · exact argsA.root.trans ((congrArg (· + 32#64) stackSame).trans argsB.root.symm)
    · exact argsA.dest.trans ((congrArg (fun p => (element p i).base) tableSame).trans argsB.dest.symm)
  unfold iterationEvents
  rw [guard_public (left.pc.trans right.pc.symm), argument_events_public (pcA.trans pcB.symm),
    Crypto.Kzg.FrMul.RISCV64.public_trace mul,
    latch_events_public ((tailPc u codeA.next.pc).trans (tailPc v codeB.next.pc).symm)]

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
