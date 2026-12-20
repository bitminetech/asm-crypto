import Proofs.BlsFastAggregateVerifyCached.X86LocateFamily

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ReadsAgree MemoryEffect ObservedByte platformState)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsXmd.X86_64 (addRR addRM rd)
open Crypto.ChaCha20.X86_64 (fromReg)


open Crypto.BlsXmd.X86_64 (wr)

def repMove : Instr := ⟨.repstrop .rep .movs .q, 3⟩

def moveDelta (s : Cpu) : Val := if s.flags.df then 0 - 8#64 else 8#64

def moveData (s : Cpu) : List DataAccess :=
  if s.regs.get .rcx = 0#64 then [] else [rd (s.regs.get .rsi),wr (s.regs.get .rdi)]

theorem rep_empty (s : Cpu) (live : s.ms = none) (count : s.regs.get .rcx = 0#64) :
    step repMove s = { s with rip := s.rip + 3#64 } := by
  simp (config := {decide := true}) [repMove,step,Cpu.stopped,Cpu.setRip,live,count]

theorem rep_step (s : Cpu) (live : s.ms = none) (count : s.regs.get .rcx ≠ 0#64) :
    step repMove s = { s with
      regs := ((s.regs.set .rsi (s.regs.get .rsi + moveDelta s)).set .rdi
        (s.regs.get .rdi + moveDelta s)).set .rcx (s.regs.get .rcx - 1#64)
      mem := s.mem.writeSize .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rsi)) } := by
  simp (config := {decide := true}) [repMove,step,Cpu.stopped,Cpu.setRip,live,count,
    RepPrefix.terminates,stringIter,moveDelta,Size.bytes,Cpu.readMem,Cpu.writeMem,Cpu.setReg,Value.writeView]

theorem rep_effect (s : Cpu) (m : Mem) (live : s.ms = none) (agree : ReadsAgree (moveData s) s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte (moveData s) true p) ∧
      (step repMove s).mem = effect.apply s.mem ∧
      step repMove {s with mem := m} = {step repMove s with mem := effect.apply m} := by
  by_cases count : s.regs.get .rcx = 0#64
  · rw [rep_empty s live count,rep_empty {s with mem := m} live count]
    exact ⟨.none,fun _ h => h.elim,rfl,rfl⟩
  · rw [rep_step s live count,rep_step {s with mem := m} live count]
    rw [moveData,if_neg count] at agree ⊢
    have val : m.readSize .q (s.regs.get .rsi) = s.mem.readSize .q (s.regs.get .rsi) :=
      Mem.readN_congr _ _ _ _ fun i hi => agree _
        ⟨_,List.mem_cons_self,rfl,i,hi,rfl⟩
    refine ⟨.write .q (s.regs.get .rdi) (s.mem.readSize .q (s.regs.get .rsi)),
      fun p hit => ⟨_,List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),rfl,hit⟩,rfl,?_⟩
    simp only [val]
    rfl

def repFamily (fast : Bool) (base : Val) : Family Unit where
  bytes := fun _ => bytes fast
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := fun _ i => i = repMove
  observes := fun _ s _ => some (moveData s)
  observes_overlay _ s m i := rfl
  memory_effect := by
    intro _ i form s m data live seen agree
    subst i
    obtain rfl := Option.some.inj seen
    exact rep_effect s m live agree
  platform := by
    intro _ i form s live
    subst i
    by_cases count : s.regs.get .rcx = 0#64
    · rw [rep_empty s live count];rfl
    · rw [rep_step s live count];rfl

#print axioms rep_empty
#print axioms rep_step
#print axioms rep_effect

end Crypto.BlsFastAggregateVerifyCached.X86_64
