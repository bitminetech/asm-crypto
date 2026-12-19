import Proofs.KzgTrustedSetupOfBytes.X86Moves
import Proofs.KzgTrustedSetupOfBytes.Series

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)

open Crypto.BlsXmd.X86_64 (rd readQ addRR)
def setupPC : Series → Nat
  | .lagrange => 69
  | .monomial => 153
  | .second => 208

def loopPC : Series → Nat
  | .lagrange => 79
  | .monomial => 163
  | .second => 219

def callPC : Series → Nat
  | .lagrange => 126
  | .monomial => 185
  | .second => 241

def returnPC : Series → Nat
  | .lagrange => 131
  | .monomial => 190
  | .second => 246

def bumpPC : Series → Nat
  | .lagrange => 140
  | .monomial => 195
  | .second => 251

def nextPC : Series → Nat
  | .lagrange => 153
  | .monomial => 208
  | .second => 261

def sourceReg : Series → GPR
  | .lagrange => .rbx
  | .monomial => .rbp
  | .second => .r12


def setupOps (c : Series) : List Instr :=
  [⟨.mov .q (.reg .r14) (.mem {base := some (sourceReg c), disp := 8#64}),
      match c with | .second => 5 | _ => 4⟩,
   ⟨.bin .add .q (.reg .r14) (.reg (sourceReg c)),3⟩,
   ⟨.bin .xor .d (.reg .r15) (.reg .r15),3⟩]

theorem setup_checked (fast : Bool) (c : Series) :
    checkFragment fast (setupPC c) (setupOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

def setup (c : Series) (s : Cpu) := execute (setupOps c) s
def header (c : Series) (s : Cpu) := s.regs.get (sourceReg c)

theorem setup_effect (c : Series) (s : Cpu) (live : s.ms = none) :
    let t := setup c s
    t.regs = (s.regs.set .r14 (s.mem.readSize .q (header c s+8#64) + header c s)).set .r15 0 ∧
    t.rip = s.rip + BitVec.ofNat 64 (loopPC c - setupPC c) ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (disch := exact live) only [setup,execute,setupOps,List.foldl_cons,List.foldl_nil,readQ,addRR]
  cases c <;> simp (config := {decide := true}) [header,sourceReg,setupPC,loopPC,Regs.get_set_ne,
    step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,
    Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Value.writeView,Value.trunc,BitVec.add_assoc]

def setupLog (c : Series) (s : Cpu) :=
  record s.rip (setupOps c) [[rd (header c s+8#64)],[],[]]

theorem setup_events (c : Series) (s : Cpu) (live : s.ms = none) :
    observations (setupOps c) s = setupLog c s := by
  have eq : observations (setupOps c) s = rangeEvents (setupOps c) s := by
    cases c <;> rfl
  rw [eq]
  simp (disch := exact live) only [setupOps,rangeEvents,setupLog,record,readQ,addRR]
  simp (config := {decide := true}) [rd,header,Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,Size.bytes]

theorem setup_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu} (c : Series)
    (pc : s.rip = base + BitVec.ofNat 64 (setupPC c)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (h : ∀ p, Crypto.X86_64.DataByte (rd (header c s+8#64)) p → canonical p = true ∧ auth.readable p) :
    LinkedReplay (profileWrapperFamily fast base) auth s (setupLog c s) (setup c s) := by
  have check := setup_checked fast c
  have data : DataGrants auth (setupOps c) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported check)
    intro e member a hit
    rw [setup_events c s live,setupLog] at member
    have j := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at j
    subst a
    exact h
  obtain ⟨events,run⟩ := wrapper_replay_image check pc image code data (setup_effect c s live).2.2.2
  have linked := profile_wrapper_linked run
  rw [replay_observes run,setup_events c s live] at linked
  exact linked

#print axioms setup_checked
#print axioms setup_effect
#print axioms setup_events
#print axioms setup_linked

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Wrapper
