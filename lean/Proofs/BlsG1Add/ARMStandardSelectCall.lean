import Proofs.BlsG1Add.ARMStandardDoubleResult
import Proofs.BlsG1Add.ARMStandardSelectorEntry
import Proofs.BlsG1Add.ARMStandardSelectorPath

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (call_state fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)

def selectorArgs (s : Arm64.State) : Arm64.State := runDecoded selectArgs s

structure SelectorArgFacts (s t : Arm64.State) : Prop where
  first : t.readReg64 .x0 = s.readReg64 .x19
  second : t.readReg64 .x1 = s.readReg64 .x20
  work : t.readReg64 .x2 = s.sp
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status

theorem selector_argument_facts (s : Arm64.State) : SelectorArgFacts s (selectorArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [selectorArgs, selectArgs, runDecoded,
      Crypto.Poly1305.ARM64.addImm, Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.State.advancePC, addWithCarry64_add, BitVec.add_assoc]

structure SelectorAddressed (l : Layout) (s : Arm64.State) : Prop where
  first : s.readReg64 .x0 = l.first
  second : s.readReg64 .x1 = l.second
  dst : s.readReg64 .x2 = l.work+576#64
  work : s.readReg64 .x3 = l.work
  output : s.readReg64 .x21 = l.destination

structure AtSelector (base : Word) (initial s : Arm64.State) (offset : Nat) : Prop where
  args : SelectorAddressed (layout initial) s
  pc : s.pc = selectorBase base + BitVec.ofNat 64 offset
  sp : s.sp = (layout initial).work
  lr : s.readReg64 .lr = base+536#64
  live : s.status = .Running
  code : ImagesLoaded base s
  ctx : Context base initial s

def selectCall : Arm64.Instr := .bl (BitVec.ofInt 64 (Crypto.BlsG1Add.StandardImage.arm64SelectDelta - 532))

def selectReached (s : Arm64.State) : Arm64.State := execute selectCall (selectorArgs s)

def selectEntered (s : Arm64.State) : Arm64.State := selectorBody (selectReached s)

private theorem call_link (s : Arm64.State) (d : Word) :
    (execute (.bl d) s).readReg64 .lr = s.pc+4#64 := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem call_destination (s : Arm64.State) (d : Word) :
    (execute (.bl d) s).pc = s.pc+d := by rw [call_state]; rfl

theorem linked_select_call {base : Word} {initial s : Arm64.State}
    (atStart : AtWrapper base initial s 520) :
    ∃ events, FamilyPath base s events (selectEntered s) ∧ AtSelector base initial (selectEntered s) 8 ∧
      (selectEntered s).mem = s.mem ∧
      events = (decodedEvents selectArgs s ++ [instructionObservation selectCall (selectorArgs s)]) ++
        decodedEvents selectorEntryCode (selectReached s) := by
  have args := selector_argument_facts s
  have liveArgs : (selectorArgs s).status = .Running := args.live.trans atStart.live
  have check := local_sites.2.2.2.1
  obtain ⟨events, replay⟩ := fragment_replay check atStart.pc (atStart.code .wrapper) liveArgs
  have code := loaded_after_replay replay (checkStraightLine_permitted check) atStart.code
  have ready : (selectorArgs s).pc = base + 532#64 := by
    rw [args.pc, atStart.pc, BitVec.add_assoc]
    rfl
  have branch := fetched_call (site := 532) ready (by decide) liveArgs (code .wrapper) local_sites.2.2.2.2.1
  have entry := selector_entry (selectReached s)
  have reachMem : (selectReached s).mem = s.mem := by
    rw [selectReached, selectCall, call_state]
    exact args.mem
  have reachPC : (selectReached s).pc = selectorBase base := by
    have relocate : 532#64 + BitVec.ofInt 64 (Crypto.BlsG1Add.StandardImage.arm64SelectDelta - 532) =
        BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.arm64SelectDelta := by decide +kernel
    rw [selectReached, selectCall, call_destination, ready, selectorBase, BitVec.add_assoc, relocate]
  have reachSp : (selectReached s).sp = (layout initial).work := by
    rw [selectReached, selectCall, call_state]
    exact args.sp.trans atStart.pointers.work
  have reachLive : (selectReached s).status = .Running := by
    rw [selectReached, selectCall, call_state]
    exact liveArgs
  have reachLink : (selectReached s).readReg64 .lr = base+536#64 := by
    rw [selectReached, selectCall, call_link, ready, BitVec.add_assoc]
    rfl
  have reachWork : (selectReached s).readReg64 .x2 = (layout initial).work := by
    rw [selectReached,selectCall,call_state]
    exact args.work.trans atStart.pointers.work
  have argsKeep := Crypto.AES128CTR.ARM64.decoded_register_frame (fun i => decide (18 ≤ i))
    selectArgs s (by decide +kernel)
  have outputPointer : (selectReached s).readReg64 .x21 = (layout initial).destination := by
    rw [selectReached,selectCall,call_state]
    have kept := argsKeep.regs 21#5 (by decide)
    change (selectorArgs s).readReg64 .x21 = s.readReg64 .x21 at kept
    simp (config := {decide := true}) [Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write]
    exact kept.trans atStart.pointers.dst
  have entered := selector_entry_path reachPC reachLive (by rw [reachMem]; exact atStart.code .selector)
  have mem : (selectEntered s).mem = s.mem := entry.memory.trans reachMem
  have selected : AtSelector base initial (selectEntered s) 8 := by
    have srcFirst : (selectReached s).readReg64 .x0 = (layout initial).first := by
      rw [selectReached,selectCall,call_state]
      exact args.first.trans atStart.pointers.first
    have srcSecond : (selectReached s).readReg64 .x1 = (layout initial).second := by
      rw [selectReached,selectCall,call_state]
      exact args.second.trans atStart.pointers.second
    refine ⟨⟨entry.first.trans srcFirst,entry.second.trans srcSecond,
      entry.dst.trans (congrArg (·+576#64) reachWork),entry.work.trans reachWork,
      ((selector_entry_frame _).regs 21#5 (by decide)).trans outputPointer⟩,
      entry.pc.trans (congrArg (·+8#64) reachPC),entry.sp.trans reachSp,entry.link.trans reachLink,
      entry.live.trans reachLive,?_ ,?_⟩
    · unfold ImagesLoaded
      rw [mem]
      exact atStart.code
    · constructor <;> rw [mem]
      exacts [atStart.context.perms, atStart.context.readable, atStart.context.modulus, atStart.context.inverse]
  refine ⟨_, (to_family_path ((replay_linked (routine := .wrapper) replay
    (checkStraightLine_permitted check)).append branch)).append entered, selected, mem, ?_⟩
  rw [replay.decoded_events]
  rfl

end Crypto.BlsG1Add.Standard.ARM64
