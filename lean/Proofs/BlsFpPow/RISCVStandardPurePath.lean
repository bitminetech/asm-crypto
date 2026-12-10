import Proofs.BlsFpPow.RISCVStandardCaptureWorking

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory)
open Crypto.Keccak256 (byteLength)

structure FetchOnly (op : Op) : Prop where
  access : ∀ s, op.accesses s = [Access.fetch s.pc op.width]
  even : op.width % 2 = 0

structure FetchLinear (op : Op) : Prop extends FetchOnly op where
  pc : ∀ s, (op.step s).pc = s.pc + BitVec.ofNat 64 op.width
  memory : ∀ s, (op.step s).mem = s.mem

theorem fetch_one {base : Addr} (c : Invocation base) {s : CPU} {op : Op} {off : Nat}
    (atSite : s.pc = base + BitVec.ofNat 64 off) (even : off % 2 = 0)
    (fits : off + op.width ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) (fact : FetchOnly op) :
    OperandMemory s (op.accesses s) := by
  rw [fact.access]
  exact fetch_only (fetch_permission placed atSite c.codeAligned even fits)

theorem fetch_linear {base : Addr} (c : Invocation base) (ops : List Op) (off : Nat) (s : CPU)
    (position : s.pc = base + BitVec.ofNat 64 off)
    (aligned : off % 2 = 0) (fits : off + (ops.map Op.width).sum ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) (each : ∀ op ∈ ops, FetchLinear op) :
    operandsAllowed base ops off s := by
  induction ops generalizing off s with
  | nil => trivial
  | cons op tail ih =>
    have here := each op List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at fits
    have grant := fetch_one c position aligned (by omega) placed here.toFetchOnly
    refine ⟨position, grant, ?_⟩
    have pc : (op.step s).pc = base + BitVec.ofNat 64 (off + op.width) := by
      rw [here.pc, position, BitVec.add_assoc, BitVec.ofNat_add]
    have place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base (op.step s).mem := (here.memory s).symm ▸ placed
    have even := here.even
    exact ih (off + op.width) (op.step s) pc (by omega) (by omega) place
      (fun i h => each i (List.mem_cons_of_mem _ h))

theorem Working.after_pure {base : Addr} {c : Invocation base} {s t : CPU} (w : Working c s)
    (stack : t.reg 2#5 = s.reg 2#5) (mem : t.mem = s.mem) : Working c t :=
  ⟨stack.trans w.stack, fun p => mem.symm ▸ w.perms p, fun p n => mem.symm ▸ w.reads p n,
    fun p => mem.symm ▸ w.external p⟩

end Crypto.BlsFpPow.RISCV64.Standard
