import Proofs.BlsFastAggregateVerifyCached.ARMCompare
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
variable {s t : State}
set_option maxRecDepth 23000
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation dataAccesses DataAccess addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.X25519.Mul.ARM64 (mov)
open Arm64
set_option maxHeartbeats 7000000

def straight (pc sp : Word) : List (List DataAccess) → List InstructionObservation
  | [] => []
  | a :: rest => ⟨pc,pc+4#64,sp,sp,a⟩ :: straight (pc+4#64) sp rest

def two (pc sp target : Word) (data : List DataAccess := []) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,data⟩,⟨pc+4#64,target,sp,sp,[]⟩]

theorem compare_end_events (s : State) :
    decodedEvents compareEnd s = two s.pc s.sp (runDecoded compareEnd s).pc := by
  simp (config := {decide := true}) [compareEnd,two,decodedEvents,instructionObservation,runDecoded,
    dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.setPState,RegFile.read,State.setPC,State.advancePC]
  split <;> rfl

theorem compare_start_events (s : State) :
    decodedEvents compareStart s = straight s.pc s.sp [[],[],[]] := by
  rfl

def pairReads (pc sp a b : Word) := straight pc sp
  [[⟨false,a,8⟩,⟨false,a+8#64,8⟩],[⟨false,b,8⟩,⟨false,b+8#64,8⟩],[],[],[],[]]

theorem compare_pair_events (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true) :
    decodedEvents comparePair s = pairReads s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b c d
  simp (config := {decide := true}) [pairReads,straight,comparePair,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execInstWithSvc,execLdp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,execLogicalShift,evalLogical,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc,a,b,c,d]

theorem Compared.events {a b c n : Word} (h : Compared s t a b c n)
    (a₁ : s.mem.canRead a 8 = true) (a₂ : s.mem.canRead (a+8#64) 8 = true)
    (b₁ : s.mem.canRead b 8 = true) (b₂ : s.mem.canRead (b+8#64) 8 = true) :
    decodedEvents comparePair t = pairReads (s.pc+n) s.sp a b := by
  rw [compare_pair_events t (by rw [h.memory,h.lhs];exact a₁)
    (by rw [h.memory,h.lhs];exact a₂) (by rw [h.memory,h.rhs];exact b₁) (by rw [h.memory,h.rhs];exact b₂),
    h.pc,h.stack,h.lhs,h.rhs]


def checkedKey (s : State) := runDecoded compareKey s

def compareEvents (pc sp dst src target : Word) :=
  straight pc sp [[],[],[]] ++ pairReads (pc+12#64) sp (dst+8#64) src ++
  pairReads (pc+36#64) sp (dst+24#64) (src+16#64) ++
  pairReads (pc+60#64) sp (dst+40#64) (src+32#64) ++ two (pc+84#64) sp target

theorem compare_events (s : State) (a : HasKey s.mem (s.readReg64 .x28+8#64)) (b : HasKey s.mem (s.readReg64 .x27)) :
    decodedEvents compareKey s = compareEvents s.pc s.sp (s.readReg64 .x28) (s.readReg64 .x27) (checkedKey s).pc := by
  have splitCode : compareKey = comparison ++ compareEnd := rfl
  have z := compare_all s a b
  rw [checkedKey,splitCode,decodedEvents_append,run_append,compare_end_events,z.pc,z.stack]
  simp only [comparison,decodedEvents_append,run_append,compare_start_events]
  have h0 := compare_initial s
  have h1 := h0.stepPair
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have h2 := h1.stepPair
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have e0 := h0.events
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have e1 := h1.events
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have e2 := h2.events
    (by simpa [BitVec.add_assoc] using a 4 (by decide))
    (by simpa [BitVec.add_assoc] using a 5 (by decide))
    (by simpa [BitVec.add_assoc] using b 4 (by decide))
    (by simpa [BitVec.add_assoc] using b 5 (by decide))
  rw [e2,e1,e0]
  simp [compareEvents,BitVec.add_assoc]

theorem checked_end (s : State) : checkedKey s = runDecoded compareEnd (runDecoded comparison s) := by
  exact run_append comparison compareEnd s

theorem checked_pc (s : State) (a : HasKey s.mem (s.readReg64 .x28+8#64))
    (b : HasKey s.mem (s.readReg64 .x27)) :
    (checkedKey s).pc = if compareAt s.mem (s.readReg64 .x28) (s.readReg64 .x27) = 0#64
      then s.pc+92#64 else s.pc+108#64 := by
  have z := compare_all s a b
  rw [checked_end,compare_end]
  simp only [State.setPC,z.pc,z.diff]
  split <;> rw [BitVec.add_assoc] <;> rfl

open Crypto.Baseline (Address)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

theorem compare_linked {base : Address} (s : State) (pc : s.pc = base + 300#64)
    (live : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (a : HasKey s.mem (s.readReg64 .x28+8#64)) (b : HasKey s.mem (s.readReg64 .x27)) :
    LinkedExecution (imageAt base) s
      (compareEvents s.pc s.sp (s.readReg64 .x28) (s.readReg64 .x27) (checkedKey s).pc)
      (checkedKey s) := by
  have ok : (checkedKey s).status = .Running := by
    rw [checked_end,compare_end]
    exact (compare_all s a b).live.trans live
  obtain ⟨ev,run⟩ := fragment_replay compare_checked pc image ok
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted compare_checked)
  rw [replay_observes run,compare_events s a b] at path
  exact path

#print axioms compare_end_events
#print axioms compare_start_events
#print axioms compare_pair_events
#print axioms Compared.events
#print axioms compare_events
#print axioms checked_end
#print axioms checked_pc
#print axioms compare_linked

end Crypto.BlsFastAggregateVerifyCached.ARM64
