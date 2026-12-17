import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMChildStack
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region Address)

variable {s u v : State} {b : Buffers} {q : Request} {fixed : Region → Prop}
  {base : Address} {c : CallSite}

structure Launch (s v u : State) (c : CallSite) (base : Address) : Prop where
  atSite : AtCall base c v
  frame : ChildStack s u
  pc : u.pc = c.target base
  link : u.readReg64 .lr = c.link base
  first : u.readReg64 .x0 = v.readReg64 .x0
  second : u.readReg64 .x1 = v.readReg64 .x1
  third : u.readReg64 .x2 = v.readReg64 .x2
  sp : u.sp = v.sp
  memory : u.mem = v.mem
  status : u.status = v.status
  fixed : FixedCPU v u
  saved0 : u.readReg64 .x19 = v.readReg64 .x19
  saved1 : u.readReg64 .x20 = v.readReg64 .x20
  saved2 : u.readReg64 .x21 = v.readReg64 .x21
  saved3 : u.readReg64 .x22 = v.readReg64 .x22
  saved4 : u.readReg64 .x23 = v.readReg64 .x23
  saved5 : u.readReg64 .x24 = v.readReg64 .x24
  saved6 : u.readReg64 .x25 = v.readReg64 .x25
  saved7 : u.readReg64 .x26 = v.readReg64 .x26
  saved8 : u.readReg64 .x27 = v.readReg64 .x27
  saved9 : u.readReg64 .x28 = v.readReg64 .x28

theorem AtCall.launch (pos : AtCall base c v) (a : EntryData s b q fixed)
    (frame : v.sp = s.sp - 96#64) :
    Launch s v (c.child base v) c base := by
  exact ⟨pos,a.child_stack frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace Launch
variable (h : Launch s v u c base)
include h

theorem stable (_a : EntryData s b q fixed) (_ready : b.Ready q) :
    b.Stable q v.mem u.mem := by
  rw [h.memory]
  exact ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

#print axioms stable
end Launch
#print axioms AtCall.launch
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
