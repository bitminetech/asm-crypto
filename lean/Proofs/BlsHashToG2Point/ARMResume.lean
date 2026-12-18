import Proofs.BlsHashToG2Point.ARMStages

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256 (stackRegion)

structure Resumed (s t : Arm64.State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  work : t.readReg64 .x21 = s.readReg64 .x21
  point : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0

variable {l : Layout} {base : BitVec 64} {s t : Arm64.State} {e : List InstructionObservation}

theorem Resumed.of_abi (pc : t.pc = s.readReg64 .lr) (live : t.status = .Running)
    (abi : Crypto.ARM64.Imported.ModeledCPUABI s t) : Resumed s t :=
  ⟨pc,abi.stack,congrFun abi.nonvolatile 3,congrFun abi.nonvolatile 4,live,
    congrFun abi.nonvolatile 0,abi.vectors,abi.fpsr,abi.threadPointer⟩

theorem Route.resumed (path : Route l base s e t) : Resumed s t := by
  cases path with
  | convert _ r =>
    have a := r.result
    exact ⟨a.pc,a.sp,a.savedRegs 4,a.savedRegs 5,a.live,a.platform.1,a.platform.2.1,a.platform.2.2.1,a.platform.2.2.2⟩
  | map _ r => exact Resumed.of_abi r.pc r.live r.abi
  | iso _ r => exact Resumed.of_abi r.serial.returns r.serial.live r.serial.abi
  | add _ r => exact Resumed.of_abi r.caller.returns r.caller.live r.abi

theorem Route.frame (room : Room l (s.sp) 2912) (path : Route l base s e t) (p : BitVec 64)
    (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.sp) 2912).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have away (v : l.Valid) (b : Block) : ¬(l.area b).Contains p :=
    fun hit => work (v.inside b p hit)
  cases path with
  | convert h r =>
    have stk (hit : (stackRegion (s.sp) 272).Contains p) : False :=
      stack ((show Room l (s.sp) 2912 from room).sub (by decide : 272 ≤ 2912) hit)
    apply r.frame
    change ¬ ((BlsFpFromBytes64.ARM64.output s).Contains p ∨ (BlsFpFromBytes64.ARM64.stack s).Contains p)
    rw [h.dst]
    exact fun a => a.elim (away h.room.valid _) stk
  | map h r =>
    have stk (hit : (stackRegion (s.sp) 2432).Contains p) : False :=
      stack ((show Room l (s.sp) 2912 from room).sub (by decide : 2432 ≤ 2912) hit)
    apply r.frame
    change ¬ ((BlsSimpleSwu.ARM64.output s).Contains p ∨ (BlsSimpleSwu.ARM64.frame s).Contains p)
    rw [h.dst]
    exact fun a => a.elim (away h.room.valid _) stk
  | iso h r =>
    have stk (hit : (stackRegion (s.sp) 1744).Contains p) : False :=
      stack ((show Room l (s.sp) 2912 from room).sub (by decide : 1744 ≤ 2912) hit)
    exact r.serial.outside p (by change ¬(BlsIsoMapG2.ARM64.outputArea s).Contains p; rw [h.output_eq]; exact away h.room.valid _) stk
  | add h r =>
    have stk (hit : (stackRegion (s.sp) 2048).Contains p) : False :=
      stack ((show Room l (s.sp) 2912 from room).sub (by decide : 2048 ≤ 2912) hit)
    apply r.frame
    change ¬ ((BlsG2Double.pointRegion (BlsG2Add.ARM64.layout s).destination).Contains p ∨
      (BlsG2Add.ARM64.stackRegion s).Contains p)
    rw [h.output]
    exact fun a => a.elim (away h.room.valid .sum) stk

#print axioms Resumed.of_abi
#print axioms Route.resumed
#print axioms Route.frame

end Crypto.BlsHashToG2Point.ARM64.Stages
