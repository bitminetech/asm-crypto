import Proofs.KzgComputeCells.X86Transfer
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation profile base s size}

structure Tested (c : Invocation profile base s size) (env : Environment c) (tick : Nat)
    (u : Cpu) (v : Cpu) : Prop where
  run : Step (c := c) env tick u (statusTrace base) v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.rip = base + (if u.regs.get .rax = 0 then 66#64 else 105#64)
  status : v.regs.get .rax = u.regs.get .rax
  dest : v.regs.get .r12 = u.regs.get .r12
  poly : v.regs.get .r13 = u.regs.get .r13

theorem test (env : Environment c) (tick : Nat)

    (idle : Idle c u) (r : Resume s s u) (pc : u.rip = base + 62#64)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : ∃ v, Tested c env tick u v := by

  obtain ⟨site,mem,regs,live⟩ := check_return pc r.live (c.target 105 (by cases profile <;> decide +kernel)) possible
  have path := status_path idle.toIntact pc r.live live
  obtain ⟨m,run,eq⟩ := move c env tick path
  let v := {checked u with mem := m}
  rw [mem] at eq
  have same (i : X86.GPR) : v.regs.get i = u.regs.get i := congrArg (·.get i) regs
  exact ⟨v,run,idle.transport eq,Preserved.of_cells c eq,
    ⟨(same _).trans r.stack,live,run.platform.trans r.platform⟩,site,same _,same _,same _⟩

#print axioms test

end Crypto.Kzg.ComputeCells.X86_64
