import Proofs.BlsFastAggregateVerifyCached.ARMLocateReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper

open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

def beforeSlot (s : State) := (keyState s).advancePC.advancePC
def hinted (s : State) := (slotState (beforeSlot s)).advancePC.advancePC.advancePC.advancePC

def hintEvent (s : State) : List InstructionObservation := [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩]

def hintEvents (s : State) :=
  let k := keyState s
  let d := slotState (beforeSlot s)
  keyEvents s ++ hintEvent k ++ hintEvent k.advancePC ++ slotEvents (beforeSlot s) ++
    hintEvent d ++ hintEvent d.advancePC ++ hintEvent d.advancePC.advancePC ++
    hintEvent d.advancePC.advancePC.advancePC

theorem hint_path {base : Address} (s : State) (pc : s.pc = base + 220#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true)
    (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    LinkedExecution (imageAt base) s (hintEvents s) (hinted s) := by
  obtain ⟨a,b,c,d,e,f⟩ := hint_sites
  have key := key_linked s pc live image r8
  have p228 : (keyState s).pc = base + 228#64 := by
    simp [keyState,State.setPC,pc,BitVec.add_assoc]
  have h228 := hint_linked (keyState s) a (by decide) p228 live image
  have p232 : ((keyState s).advancePC).pc = base + 232#64 := by
    simp [keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have h232 := hint_linked ((keyState s).advancePC) b (by decide) p232 live image
  have p236 : (beforeSlot s).pc = base + 236#64 := by
    simp [beforeSlot,keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have slot := slot_linked (beforeSlot s) p236 live image r16
  have p252 : ((slotState (beforeSlot s))).pc = base + 252#64 := by
    simp [beforeSlot,slotState,keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have h252 := hint_linked ((slotState (beforeSlot s))) c (by decide) p252 live image
  have p256 : ((slotState (beforeSlot s)).advancePC).pc = base + 256#64 := by
    simp [beforeSlot,slotState,keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have h256 := hint_linked ((slotState (beforeSlot s)).advancePC) d (by decide) p256 live image
  have p260 : ((slotState (beforeSlot s)).advancePC.advancePC).pc = base + 260#64 := by
    simp [beforeSlot,slotState,keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have h260 := hint_linked ((slotState (beforeSlot s)).advancePC.advancePC) e (by decide) p260 live image
  have p264 : ((slotState (beforeSlot s)).advancePC.advancePC.advancePC).pc = base + 264#64 := by
    simp [beforeSlot,slotState,keyState,State.setPC,State.advancePC,pc,BitVec.add_assoc]
  have h264 := hint_linked ((slotState (beforeSlot s)).advancePC.advancePC.advancePC) f (by decide) p264 live image

  exact ((((((key.append h228).append h232).append slot).append h252).append h256).append
    h260).append h264

theorem hint_pc (s : State) : (hinted s).pc = s.pc + 48#64 := by
  simp [hinted,beforeSlot,slotState,keyState,State.setPC,State.advancePC,BitVec.add_assoc]

theorem hint_equal (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (cache : s.readReg64 .x21 = t.readReg64 .x21) : hintEvents s = hintEvents t := by
  have addr (u : State) : (beforeSlot u).readReg64 .x21 = u.readReg64 .x21 := rfl
  simp only [hintEvents,keyEvents,slotEvents,hintEvent,addr]
  simp [beforeSlot,slotState,keyState,State.setPC,State.advancePC,pc,sp,cache]

theorem hint_addresses (s : State) :
    (keyState s).readReg64 .x13 = inputAt s (s.readReg64 .x11) ∧
    (slotState (beforeSlot s)).readReg64 .x13 = slotAt s (s.readReg64 .x11) := by
  exact ⟨rfl,rfl⟩

#print axioms hint_path
#print axioms hint_pc
#print axioms hint_equal
#print axioms hint_addresses

end Crypto.BlsFastAggregateVerifyCached.ARM64.Wrapper
