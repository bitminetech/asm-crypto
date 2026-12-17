import Proofs.KzgComputeBlobKzgProof.ARMLaunch
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

structure Tested (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (statusTrace base u.sp (u.readReg64 .x0)) v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.pc = base + (if u.readReg64 .x0 = 0 then 108#64 else 184#64)
  status : v.readReg64 .x0 = u.readReg64 .x0
  setup : v.readReg64 .x19 = u.readReg64 .x19
  dest : v.readReg64 .x23 = u.readReg64 .x23
  poly : v.readReg64 .x24 = u.readReg64 .x24
  z : v.readReg64 .x21 = u.readReg64 .x21
  scalar : v.readReg64 .x25 = u.readReg64 .x25
  inputPtr : v.readReg64 .x20 = u.readReg64 .x20

theorem test (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (r : Resume s s u) (pc : u.pc = base + 104#64)

    : ∃ v, Tested c env tick u v := by
  obtain ⟨site,mem,regs⟩ := check_return pc
  obtain ⟨path,rights⟩ := status_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,cells⟩ := move env tick path rights
  obtain ⟨vpc,stack,live,reg⟩ := project proj
  have fix : Anchor s (checked u) := by
    rw [checked,status_effect]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have start : (checked u).sp = u.sp ∧ (checked u).status = u.status := by
    rw [checked,status_effect]
    exact ⟨rfl,rfl⟩
  have anchor := fix.projected proj
  have resume : Resume s s v :=
    ⟨stack.trans (start.1.trans r.stack),live.trans (start.2.trans r.live),
      anchor.thread,anchor.vectors,anchor.fpsr,anchor.x18⟩
  have same (i : Arm64.Reg) : v.readReg64 i = u.readReg64 i := (reg i).trans (regs i)
  have eq (p : Address) (hit : (scope rom base s size).protected p) :
      v.mem.cells p = u.mem.cells p := (cells p hit).symm.trans (congrArg (·.cells p) mem)
  exact ⟨v,run,idle.transport eq,Preserved.of_cells c eq,resume,
    vpc.trans site,same _,same _,same _,same _,same _,same _,same _⟩

#print axioms test

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
