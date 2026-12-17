import Proofs.KzgComputeCellsAndKzgProofs.RISCVTransfer
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg)

variable {base : Addr} {s u v : CPU} {size : Nat}
    {c : Invocation rom base s size}

structure Tested (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (m : Machine) (u : CPU) (last : Machine) (v : CPU) : Prop where
  run : Step env tick m u (statusTrace base) last v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.pc = base + (if u.reg 10#5 = 0 then 72#64 else 108#64)
  status : v.reg 10#5 = u.reg 10#5
  setup : v.reg 9#5 = u.reg 9#5
  dest : v.reg 20#5 = u.reg 20#5
  proofs : v.reg 21#5 = u.reg 21#5
  poly : v.reg 22#5 = u.reg 22#5

theorem test (env : Environment rom base s size) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (idle : Idle c u) (r : Resume s s u) (pc : u.pc = base + 70#64)

    : ∃ last v, Tested c env tick m u last v := by
  obtain ⟨site,mem,regs⟩ := check_return pc
  obtain ⟨path,rights⟩ := status_path idle.toIntact pc
  obtain ⟨last,v,run,agree,_⟩ := move c env tick board view idle.toIntact.code path rights
  have cells : Crypto.ARM64.Imported.SameCellsOn (scope rom base s size).protected (checked u).mem v.mem :=
    agree.memory
  have vpc : v.pc = (checked u).pc := agree.pc.symm
  have same (i : Reg) : v.reg i = u.reg i := by
    apply Eq.trans _ (regs i)
    unfold CPU.reg
    rw [← agree.registers]
    rfl
  have resume : Resume s s v := ⟨(same _).trans r.stack,(same _).trans r.gp,(same _).trans r.tp⟩
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (cells p hit).symm.trans (congrArg (·.cells p) mem)
  exact ⟨last,v,run,idle.transport eq,Preserved.of_cells c eq,resume,
    vpc.trans site,same _,same _,same _,same _,same _⟩

#print axioms test

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
