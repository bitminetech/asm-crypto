import Proofs.KzgComputeKzgProof.ARMBranch
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.Baseline (CallAccess)
variable {base : Word} {s u : State} {size : Nat} {c : Invocation rom base s size}

def pointChecked (s : State) := execute decodeBranch s

theorem point_return (site : u.pc = base + 112#64)
    : (pointChecked u).pc = base + (if u.readReg64 .x0 = 0 then 116#64 else 172#64) ∧
      (pointChecked u).mem = u.mem ∧ (∀ r, (pointChecked u).readReg64 r = u.readReg64 r) := by
  rw [pointChecked,decode_effect]
  simp only [Arm64.State.setPC,site,BitVec.add_assoc]
  split <;> exact ⟨rfl,trivial,fun _ => rfl⟩

def pointTrace (base sp status : Word) : Trace :=
  [⟨base + 112#64,base + (if status = 0 then 116#64 else 172#64),sp,sp,[]⟩]

theorem point_path (h : Intact c u) (pc : u.pc = base + 112#64) (live : u.status = .Running) :
    LinkedExecution (imageAt base) u (pointTrace base u.sp (u.readReg64 .x0)) (pointChecked u) ∧
    Allowed rom base s size (pointTrace base u.sp (u.readReg64 .x0)) := by
  have step := jump decoded_decoded (.localStep (by decide)) pc (by decide) h.loaded live
    (by rw [decode_effect];exact live)
  have obs : [instructionObservation decodeBranch u] = pointTrace base u.sp (u.readReg64 .x0) := by
    change [InstructionObservation.mk u.pc (pointChecked u).pc u.sp (pointChecked u).sp []] = _
    rw [(point_return pc).1,pointChecked,decode_effect]
    rw [pc]
    rfl
  rw [obs] at step
  refine ⟨step,?_⟩
  intro e hit
  obtain rfl := List.mem_singleton.mp hit
  exact c.fetch 112 (by decide) (base + (if u.readReg64 .x0 = 0 then 116#64 else 172#64)) u.sp

structure PointTested (c : Invocation rom base s size) (env : Environment rom base s size) (tick : Nat)
    (u : State) (v : State) : Prop where
  run : Step env tick u (pointTrace base u.sp (u.readReg64 .x0)) v
  idle : Idle c v
  kept : Preserved c u v
  resume : Resume s s v
  pc : v.pc = base + (if u.readReg64 .x0 = 0 then 116#64 else 172#64)
  status : v.readReg64 .x0 = u.readReg64 .x0
  setup : v.readReg64 .x19 = u.readReg64 .x19
  dest : v.readReg64 .x23 = u.readReg64 .x23
  poly : v.readReg64 .x25 = u.readReg64 .x25
  z : v.readReg64 .x21 = u.readReg64 .x21
  y : v.readReg64 .x24 = u.readReg64 .x24
  scalar : v.readReg64 .x26 = u.readReg64 .x26

theorem test_point (env : Environment rom base s size) (tick : Nat)

    (idle : Idle c u) (r : Resume s s u) (pc : u.pc = base + 112#64)

    : ∃ v, PointTested c env tick u v := by
  obtain ⟨site,mem,regs⟩ := point_return pc
  obtain ⟨path,rights⟩ := point_path idle.toIntact pc r.live
  obtain ⟨v,run,proj,cells⟩ := move env tick path rights
  obtain ⟨vpc,stack,live,reg⟩ := project proj
  have fix : Anchor s (pointChecked u) := by
    rw [pointChecked,decode_effect]
    exact ⟨r.thread,r.vectors,r.fpsr,r.x18⟩
  have start : (pointChecked u).sp = u.sp ∧ (pointChecked u).status = u.status := by
    rw [pointChecked,decode_effect]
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

#print axioms test_point

end Crypto.Kzg.ComputeKzgProof.ARM64
