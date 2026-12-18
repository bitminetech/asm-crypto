import Proofs.BlsExpandMessageXmd.ARMEffects

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

structure Readable (s : State) : Prop where
  length : s.mem.canRead (s.readReg64 .x2) 8 = true
  msg : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true
  dst : s.mem.canRead (s.readReg64 .x1+16#64) 8 = true
  work : s.mem.canRead (s.readReg64 .x3) 8 = true
  output : s.mem.canRead (s.readReg64 .x4) 8 = true

def route (s : State) := path (msg s) (dst s) (len s) (work s) (outSize s)

def destination : Path → Nat
  | .length => 128
  | .expand => 96
  | _ => 160

def stage1 (s : State) := afterLength s
def stage2 (s : State) := afterCounts (stage1 s)
def stage3 (s : State) := afterFixed (stage2 s)
def stage4 (s : State) := afterScratch (stage3 s)
def stage5 (s : State) := afterOutput (stage4 s)

def lastState (s : State) : Path → State
  | .length => (stage1 s)
  | .counts => (stage2 s)
  | .fixed => (stage3 s)
  | .scratch => (stage4 s)
  | .output | .expand => (stage5 s)

def gateCode : Path → List Instr
  | .length => lengthGate
  | .counts => lengthGate ++
      countsGate
  | .fixed => lengthGate ++
      countsGate ++
      fixedGate
  | .scratch => lengthGate ++
      countsGate ++
      fixedGate ++
      scratchGate
  | .output | .expand => lengthGate ++
      countsGate ++
      fixedGate ++
      scratchGate ++
      outputGate

def gateEvents (s : State) : Path → List InstructionObservation
  | .length => decodedEvents lengthGate s
  | .counts => decodedEvents lengthGate s ++
      decodedEvents countsGate (stage1 s)
  | .fixed => decodedEvents lengthGate s ++
      decodedEvents countsGate (stage1 s) ++
      decodedEvents fixedGate (stage2 s)
  | .scratch => decodedEvents lengthGate s ++
      decodedEvents countsGate (stage1 s) ++
      decodedEvents fixedGate (stage2 s) ++
      decodedEvents scratchGate (stage3 s)
  | .output | .expand => decodedEvents lengthGate s ++
      decodedEvents countsGate (stage1 s) ++
      decodedEvents fixedGate (stage2 s) ++
      decodedEvents scratchGate (stage3 s) ++
      decodedEvents outputGate (stage4 s)

theorem gate_allowed (p : Path) : (gateCode p).all localInstruction = true := by
  cases p <;> decide +kernel

theorem gate_length (s : State) (p : Path) : (gateEvents s p).length ≤ 17 := by
  cases p <;> simp [gateEvents,lengthGate,countsGate,fixedGate,scratchGate,outputGate]

structure GateRun (base : Word) (s : State) (p : Path) : Prop where
  replay : Replay (programAt outer base) s (gateCode p) (gateEvents s p) (lastState s p)
  pc : (lastState s p).pc = addr base (destination p)

theorem gate_run {base : Word} (s : State) (read : Readable s)
    (loaded : (programAt outer base).CodeLoaded s.mem) (live : s.status = .Running)
    (start : s.pc = addr base 28) : GateRun base s (route s) := by
  unfold route path
  have h1 : runDecoded lengthGate s = (stage1 s) := length_effect s read.length
  have l1 : (programAt outer base).CodeLoaded s.mem := loaded
  have a1 : (stage1 s).status = .Running := live
  have r1 := fragment fragments.2.1 start l1 (by rw [h1];exact a1)
  rw [h1] at r1
  have pc1 : (stage1 s).pc = s.pc + (if (len s).toNat > maxLength then 100#64 else 16#64) := rfl
  rw [start] at pc1
  by_cases stop1 : (len s).toNat > maxLength
  · rw [if_pos stop1]
    refine ⟨r1,?_⟩
    change (stage1 s).pc = addr base 128
    rw [pc1,if_pos stop1,addr,addr,BitVec.add_assoc]
    rfl
  rw [if_neg stop1]
  have next1 : (stage1 s).pc = addr base 44 := by
    rw [pc1,if_neg stop1,addr,addr,BitVec.add_assoc]
    rfl
  have h2 : runDecoded countsGate (stage1 s) = (stage2 s) := counts_effect (stage1 s) read.msg read.dst
  have l2 : (programAt outer base).CodeLoaded (stage1 s).mem := loaded
  have a2 : (stage2 s).status = .Running := live
  have r2 := fragment fragments.2.2.1 next1 l2 (by rw [h2];exact a2)
  rw [h2] at r2
  have pc2 : (stage2 s).pc = (stage1 s).pc + (if (msg s + dst s).toNat < (dst s).toNat then 116#64 else 16#64) := rfl
  rw [next1] at pc2
  have all2 := r1.append r2
  by_cases stop2 : (msg s + dst s).toNat < (dst s).toNat
  · rw [if_pos stop2]
    refine ⟨all2,?_⟩
    change (stage2 s).pc = addr base 160
    rw [pc2,if_pos stop2,addr,addr,BitVec.add_assoc]
    rfl
  rw [if_neg stop2]
  have next2 : (stage2 s).pc = addr base 60 := by
    rw [pc2,if_neg stop2,addr,addr,BitVec.add_assoc]
    rfl
  have h3 : runDecoded fixedGate (stage2 s) = (stage3 s) := fixed_effect (stage2 s)
  have l3 : (programAt outer base).CodeLoaded (stage2 s).mem := loaded
  have a3 : (stage3 s).status = .Running := live
  have r3 := fragment fragments.2.2.2.1 next2 l3 (by rw [h3];exact a3)
  rw [h3] at r3
  have pc3 : (stage3 s).pc = (stage2 s).pc + (if (msg s + dst s + 4096).toNat < 4096 then 100#64 else 8#64) := rfl
  rw [next2] at pc3
  have all3 := all2.append r3
  by_cases stop3 : (msg s + dst s + 4096).toNat < 4096
  · rw [if_pos stop3]
    refine ⟨all3,?_⟩
    change (stage3 s).pc = addr base 160
    rw [pc3,if_pos stop3,addr,addr,BitVec.add_assoc]
    rfl
  rw [if_neg stop3]
  have next3 : (stage3 s).pc = addr base 68 := by
    rw [pc3,if_neg stop3,addr,addr,BitVec.add_assoc]
    rfl
  have h4 : runDecoded scratchGate (stage3 s) = (stage4 s) := scratch_effect (stage3 s) read.work
  have l4 : (programAt outer base).CodeLoaded (stage3 s).mem := loaded
  have a4 : (stage4 s).status = .Running := live
  have r4 := fragment fragments.2.2.2.2.1 next3 l4 (by rw [h4];exact a4)
  rw [h4] at r4
  have pc4 : (stage4 s).pc = (stage3 s).pc + (if (work s).toNat < (msg s + dst s + 4096).toNat then 92#64 else 12#64) := rfl
  rw [next3] at pc4
  have all4 := all3.append r4
  by_cases stop4 : (work s).toNat < (msg s + dst s + 4096).toNat
  · rw [if_pos stop4]
    refine ⟨all4,?_⟩
    change (stage4 s).pc = addr base 160
    rw [pc4,if_pos stop4,addr,addr,BitVec.add_assoc]
    rfl
  rw [if_neg stop4]
  have next4 : (stage4 s).pc = addr base 80 := by
    rw [pc4,if_neg stop4,addr,addr,BitVec.add_assoc]
    rfl
  have h5 : runDecoded outputGate (stage4 s) = (stage5 s) := output_effect (stage4 s) read.output
  have l5 : (programAt outer base).CodeLoaded (stage4 s).mem := loaded
  have a5 : (stage5 s).status = .Running := live
  have r5 := fragment fragments.2.2.2.2.2.1 next4 l5 (by rw [h5];exact a5)
  rw [h5] at r5
  have pc5 : (stage5 s).pc = (stage4 s).pc + (if (outSize s).toNat < (len s + 24).toNat then 80#64 else 16#64) := rfl
  rw [next4] at pc5
  have all5 := all4.append r5
  by_cases stop5 : (outSize s).toNat < (len s + 24).toNat
  · rw [if_pos stop5]
    refine ⟨all5,?_⟩
    change (stage5 s).pc = addr base 160
    rw [pc5,if_pos stop5,addr,addr,BitVec.add_assoc]
    rfl
  rw [if_neg stop5]
  have next5 : (stage5 s).pc = addr base 96 := by
    rw [pc5,if_neg stop5,addr,addr,BitVec.add_assoc]
    rfl
  exact ⟨all5,next5⟩

#print axioms gate_allowed
#print axioms gate_length
#print axioms gate_run

end Crypto.BlsExpandMessageXmd.ARM64
