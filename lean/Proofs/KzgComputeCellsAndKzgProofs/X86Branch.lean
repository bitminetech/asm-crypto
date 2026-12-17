import Proofs.KzgComputeCellsAndKzgProofs.X86Transfer
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

structure Tested (c : Invocation rom profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (statusTrace base) v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.rip = base + (if u.regs.get .rax = 0 then 79#64 else 123#64)
  status : v.regs.get .rax = u.regs.get .rax
  setup : v.regs.get .rbx = u.regs.get .rbx
  dest : v.regs.get .r13 = u.regs.get .r13
  proofs : v.regs.get .r14 = u.regs.get .r14
  poly : v.regs.get .r15 = u.regs.get .r15

theorem test (env : Environment c) (tick : Nat)

    (idle : Idle c u) (r : Resume s s u) (pc : u.rip = base + 75#64)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : ∃ v, Tested c env tick u v := by

  obtain ⟨site,mem,regs,live⟩ := check_return pc r.live (c.target 123 (by cases profile <;> decide +kernel)) possible
  have path := status_path idle.toIntact pc r.live live
  obtain ⟨m,run,eq⟩ := move c env tick path
  let v := {checked u with mem := m}
  rw [mem] at eq
  have same (i : X86.GPR) : v.regs.get i = u.regs.get i := congrArg (·.get i) regs
  exact ⟨v,run,idle.transport eq,Preserved.of_cells c eq,
    ⟨(same _).trans r.stack,live,run.platform.trans r.platform⟩,site,same _,same _,same _,same _,same _⟩

#print axioms test

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
