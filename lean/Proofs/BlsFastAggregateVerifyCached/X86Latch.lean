import Proofs.BlsFastAggregateVerifyCached.X86MovePair

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Shift

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)


open Crypto.BlsXmd.X86_64 (rd record record_data Granted)
open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)
open Crypto.Poly1305.X86_64 (move loadWord move_effect load_word_effect lea_word_effect)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

variable {fast : Bool} {base : Val} {ra rb : Authority} {s t : Cpu}


open Crypto.BlsXmd.X86_64 (wr)

def counter (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp+312#64)
def remaining (s : Cpu) := counter s - 1#64

def latchCode : List Instr :=
  [⟨.bin .sub .q (.mem {base := some .rsp,disp := 312#64}) (.imm 1#64),9⟩,⟨.jcc .ne (-639#64),6⟩]

def latched (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 312#64) (remaining s)
          flags := Flags.sub .q (counter s) 1#64 s.flags
          rip := s.rip + if remaining s = 0#64 then 15#64 else -624#64}

theorem latch_checked (fast : Bool) : checkFragment fast 901 latchCode = true := by
  cases fast <;> decide +kernel

theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.mem {base := some .rsp,disp := 312#64}) (.imm 1#64),9⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp+312#64) (remaining s)
              flags := Flags.sub .q (counter s) 1#64 s.flags
              rip := s.rip + 9#64} := by
  rw [step]
  simp (config := {decide := true}) [Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,
    Cpu.setRip,Cpu.setFlags,Ea.addr,Ea.offset,Flags.subResult,counter,remaining]

theorem latch_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip + -624#64) = true) :
    execute latchCode s = latched s := by
  simp only [latchCode,execute,List.foldl_cons,List.foldl_nil,decrement s live]
  rw [near_branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [latched,remaining,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,
    Cc.eval,BitVec.add_assoc]
  all_goals split <;> simp_all

def latchRows (s : Cpu) := [[rd (s.regs.get .rsp+312#64),wr (s.regs.get .rsp+312#64)],[]]
def latchTrace (s : Cpu) := record s.rip latchCode (latchRows s)

theorem latch_obs (s : Cpu) (live : s.ms = none) : observations latchCode s = latchTrace s := by
  simp only [latchTrace,latchCode,latchRows,observations,record,decrement s live]
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    localAccesses,dataAccesses,operandAccess,rd,wr,Ea.addr,Ea.offset,Size.bytes]

theorem latch_path (s : Cpu) (pc : s.rip = base+901#64) (live : s.ms = none)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base ra)
    (access : ∀ d ∈ (latchRows s).flatten, Granted ra d)
    (can : canonical (base+277#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) ra s (latchTrace s) (latched s) := by
  have data : DataGrants ra latchCode s := by
    refine grants_from_events _ _ _ ?_ (checked_supported (latch_checked fast))
    intro e member d hit
    rw [latch_obs s live,latchTrace] at member
    exact access d (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  have done := latch_effect s live (by rw [pc,BitVec.add_assoc];exact can)
  obtain ⟨_,path⟩ := wrapper_replay_image (latch_checked fast) pc image code data (by rw [done];exact live)
  rw [← latch_obs s live,← replay_observes path,← done]
  exact profile_wrapper_linked path

#print axioms latch_checked
#print axioms decrement
#print axioms latch_effect
#print axioms latch_obs
#print axioms latch_path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Shift
