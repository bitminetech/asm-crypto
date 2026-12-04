import Proofs.AES128GHASH.X86.Boundary

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset restoredState restored_stack_and_link restored_register store64_outside)

def openCall (s : Cpu) : Cpu := execute loadState (execute frameEnter s)
def finishCall (s : Cpu) : Cpu := execute frameReturn (execute storeState (execute emptyGate s))
def runCall (s : Cpu) : Cpu := finishCall (runBody (openCall s))

structure SerialResult {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  output : (limbsAt out.mem (yRegion call.cpu).base).pack = call.reference
  live : out.ms = none
  returnPc : out.rip = call.cpu.mem.readSize .q (linkRegion call.cpu).base
  rsp : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = call.cpu.regs.get (Crypto.X86_64.savedReg i)
  frame : ∀ p, (callScope base call.cpu).protected p → ¬ (yRegion call.cpu).Contains p →
    ¬ (frameRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem frame_valid {base : Val} (call : Invocation base) : (frameRegion call.cpu).Valid :=
  stackRegion_valid _ _ call.stackSpace

private theorem saved_base (s : Cpu) : savedBase s = (frameRegion s).base + 24#64 := by
  change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 72#64 + 24#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem outside_frame {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (frameRegion call.cpu).Contains p) : 72 ≤ (p - (frameRegion call.cpu).base).toNat :=
  caller_outside_delta _ (frame_valid call) p outside

private theorem outside_saves {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (frameRegion call.cpu).Contains p) : 48 ≤ (p - savedBase call.cpu).toNat := by
  have bound := outside_frame call p outside
  rw [saved_base, ← BitVec.sub_sub, BitVec.toNat_sub_of_le]
  · change 48 ≤ (p - (frameRegion call.cpu).base).toNat - 24
    omega
  · rw [BitVec.le_def]
    change 24 ≤ (p - (frameRegion call.cpu).base).toNat
    omega

theorem frame_immutable {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (frameRegion call.cpu).Contains p) : (openCall call.cpu).mem.read p = call.cpu.mem.read p := by
  have frame := frame_open call.cpu call.live
  have load := load_state_effect (execute frameEnter call.cpu) frame.2.2.2.1
  unfold openCall
  rw [load.memory]
  exact frame_keeps_bytes call.cpu call.live _ (outside_saves call p outside)

private theorem frame_excludes_shared {base : Val} (call : Invocation base) (p : Val)
    (shared : (callScope base call.cpu).shared p) : ¬ (frameRegion call.cpu).Contains p :=
  fun overlap => call.separate p (.inr overlap) shared

theorem source_apart {base : Val} (call : Invocation base) (i : Nat)
    (inside : i < (count call.cpu).toNat) :
    72 ≤ (call.cpu.regs.get .rdx + BitVec.ofNat 64 i - (frameRegion call.cpu).base).toNat := by
  apply outside_frame call
  apply frame_excludes_shared call
  exact .inr (.inl (caller_region_contains_offset _ call.sourceValid i inside))

attribute [local irreducible] execute runBody

set_option maxRecDepth 8192 in
private theorem opened_reference {base : Val} (call : Invocation base) :
    bodyReference (openCall call.cpu) = call.reference := by
  let s := call.cpu
  let opened := openCall s
  let pushed := execute frameEnter s
  have frame := frame_open s call.live
  have load := load_state_effect pushed frame.2.2.2.1
  have rd : opened.regs.get .rdx = s.regs.get .rdx :=
    (load.kept .rdx (by simp)).trans (frame.2.2.2.2.2 .rdx (by decide))
  have len : count opened = count s :=
    (load.kept .rcx (by simp)).trans (frame.2.2.2.2.2 .rcx (by decide))
  have yReg : pushed.regs.get .rdi = s.regs.get .rdi := frame.2.2.2.2.2 .rdi (by decide)
  have hReg : pushed.regs.get .rsi = s.regs.get .rsi := frame.2.2.2.2.2 .rsi (by decide)
  have initialY : (limbsAt pushed.mem (s.regs.get .rdi)).pack = (limbsAt s.mem (s.regs.get .rdi)).pack := by
    apply limbsAt_congr
    intro i within
    have belongs := caller_region_contains_offset _ call.stateValid i within
    have original := frame_immutable call _ (fun overlap => call.stateFrame _ ⟨belongs, overlap⟩)
    exact (congrArg (fun m : Mem => m.read (s.regs.get .rdi + BitVec.ofNat 64 i)) load.memory).symm.trans original
  have initialH : (limbsAt pushed.mem (s.regs.get .rsi)).pack = (limbsAt s.mem (s.regs.get .rsi)).pack := by
    apply limbsAt_congr
    intro i within
    have belongs := caller_region_contains_offset _ call.keyValid i within
    have original := frame_immutable call _ (frame_excludes_shared call _ (.inl belongs))
    exact (congrArg (fun m : Mem => m.read (s.regs.get .rsi + BitVec.ofNat 64 i)) load.memory).symm.trans original
  have text : message opened.mem (s.regs.get .rdx) (count s).toNat =
      message s.mem (s.regs.get .rdx) (count s).toNat := by
    unfold message AES128GHASH.RV64.message
    congr 2
    apply List.map_congr_left
    intro i inRange
    have inside := List.mem_range.mp inRange
    have belongs := caller_region_contains_offset _ call.sourceValid i inside
    have unchanged := frame_immutable call _ (frame_excludes_shared call _ (.inr (.inl belongs)))
    simp only [Crypto.X86_64.byteView_read]
    exact congrArg UInt8.ofBitVec unchanged
  change bodyReference opened = _
  unfold bodyReference
  have roll : (values opened.regs).input = limbsAt pushed.mem (pushed.regs.get .rdi) := load.state
  have key : Limbs.mk (opened.regs.get .r10) (opened.regs.get .r11) = limbsAt pushed.mem (pushed.regs.get .rsi) := load.key
  rw [roll, key, yReg, hReg, initialY, initialH, rd, len, text]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem run_call_correct {base : Val} (call : Invocation base) : SerialResult call (runCall call.cpu) := by
  let s := call.cpu
  let frame := execute frameEnter s
  let opened := openCall s
  let processed := runBody opened
  let last := execute emptyGate processed
  let written := execute storeState last
  let out := execute frameReturn written
  have stack := frame_open s call.live
  have entry := load_state_effect frame stack.2.2.2.1
  have pc : opened.rip = base + 0x2b#64 := by
    rw [show opened.rip = _ from entry.pc, show frame.rip = _ from stack.2.1, show s.rip = base from call.entry,
      BitVec.add_assoc]
    rfl
  have rp : opened.regs.get .rsp = (frameRegion s).base :=
    (entry.kept .rsp (by simp)).trans stack.1
  have dp : opened.regs.get .rdx = s.regs.get .rdx :=
    (entry.kept .rdx (by simp)).trans (stack.2.2.2.2.2 .rdx (by decide))
  have len : count opened = count s :=
    (entry.kept .rcx (by simp)).trans (stack.2.2.2.2.2 .rcx (by decide))
  have apart : ∀ i < (count opened).toNat, 16 ≤ (opened.regs.get .rdx + BitVec.ofNat 64 i - opened.regs.get .rsp).toNat := by
    intro i within
    rw [len] at within
    rw [dp, rp]
    exact Nat.le_trans (by decide) (source_apart call i within)
  have df : opened.flags.df = false := entry.direction.trans (stack.2.2.2.2.1.trans call.direction)
  have body : BodyResult opened processed := run_body_effect pc call.targets entry.live df apart
  obtain ⟨_, gate⟩ := gate_empty_case (body.pc.trans pc) call.targets body.live body.count
  have store := store_state_effect last gate.live
  have outY : last.regs.get .rbp = (yRegion s).base :=
    (congrArg (fun r : Regs => r.get .rbp) gate.regs).trans ((body.regs .rbp (by simp [loopRegs])).trans
      (entry.remembered.trans (stack.2.2.2.2.2 .rdi (by decide))))
  have outSP : written.regs.get .rsp = (frameRegion s).base :=
    (store.kept .rsp (by decide) (by decide)).trans ((congrArg (fun r : Regs => r.get .rsp) gate.regs).trans
      ((body.regs .rsp (by simp [loopRegs])).trans rp))
  have bodyStable (p : Val) (outside : 16 ≤ (p - (frameRegion s).base).toNat) :
      processed.mem.read p = opened.mem.read p := body.frame p (by rw [rp]; exact outside)
  have storeStable (p : Val) (outside : ¬ (yRegion s).Contains p) : written.mem.read p = last.mem.read p := by
    have away : 16 ≤ (p - (yRegion s).base).toNat := caller_outside_delta _ call.stateValid p outside
    rw [store.memory, outY]
    have awayLow : 8 ≤ (p - ((yRegion s).base + 8#64)).toNat := by
      rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le]
      · change 8 ≤ (p - (yRegion s).base).toNat - 8
        omega
      · rw [BitVec.le_def]
        change 8 ≤ (p - (yRegion s).base).toNat
        omega
    rw [store64_outside _ _ _ _ awayLow, store64_outside _ _ _ _ (by omega)]
  have returnSlot : written.regs.get .rsp + 72#64 = s.regs.get .rsp := by
    rw [outSP]
    change s.regs.get .rsp - 72#64 + 72#64 = _
    rw [BitVec.sub_add_cancel]
  have returnValue : written.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Mem.readN_congr
    intro i within
    let p := s.regs.get .rsp + BitVec.ofNat 64 i
    have owned : (linkRegion s).Contains p := caller_region_contains_offset _ call.linkValid i within
    have shared : (callScope base s).shared p := .inr (.inr (.inl owned))
    have notY : ¬ (yRegion s).Contains p := fun overlap => call.separate p (.inl overlap) shared
    have notFrame := frame_excludes_shared call p shared
    exact (storeStable p notY).trans ((congrArg (fun m : Mem => m.read p) gate.memory).trans
      ((bodyStable p (Nat.le_trans (by decide) (outside_frame call p notFrame))).trans
        (frame_immutable call p notFrame)))
  have restore : out = restoredState written 24#64 4 := by
    apply frame_restoration written store.live
    rw [returnSlot, returnValue]
    exact call.linkCanonical
  have about := restored_stack_and_link written 24#64 4
  have retBase : written.regs.get .rsp + 24#64 + 48#64 = s.regs.get .rsp := by
    rw [BitVec.add_assoc]
    exact returnSlot
  have outMem : out.mem = written.mem := (congrArg Cpu.mem restore).trans about.2.2
  have matched : (values processed.regs).input.pack = call.reference := body.hash.trans (opened_reference call)
  have writtenWords : (limbsAt written.mem (yRegion s).base).pack = call.reference := by
    rw [← outY, store.words, gate.regs]
    exact matched
  have openedMem : opened.mem = frame.mem := entry.memory
  have slotStable (i : Fin 6) :
      written.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        frame.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    apply Mem.readN_congr
    intro j within
    change j < 8 at within
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    have addr : p = (frameRegion s).base + BitVec.ofNat 64 (24 + savedOffset i + j) := by
      unfold p
      rw [saved_base]
      change (frameRegion s).base + BitVec.ofNat 64 24 + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j = _
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    have limit := i.isLt
    have localStack : (frameRegion s).Contains p := by
      rw [addr]
      apply caller_region_contains_offset _ (frame_valid call) _
      change 24 + savedOffset i + j < 72
      unfold savedOffset
      omega
    have notY : ¬ (yRegion s).Contains p := fun belongs => call.stateFrame p ⟨belongs, localStack⟩
    have nonScratch : 16 ≤ (p - (frameRegion s).base).toNat := by
      rw [addr, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold savedOffset; omega)]
      omega
    exact (storeStable p notY).trans ((congrArg (fun m : Mem => m.read p) gate.memory).trans
      ((bodyStable p nonScratch).trans (congrArg (fun m : Mem => m.read p) openedMem)))
  have shape : runCall s = out := rfl
  rw [shape]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [outMem]; exact writtenWords
  · rw [restore, Crypto.HMACSHA256.X86_64.restored_live]; exact store.live
  · rw [restore, about.2.1, retBase, returnValue]
    rfl
  · rw [restore, about.1, show written.regs.get .rsp + 24#64 + 56#64 = s.regs.get .rsp + 8#64 by
      rw [outSP]
      change s.regs.get .rsp - 72#64 + 24#64 + 56#64 = _
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl]
  · intro i
    rw [restore, restored_register]
    change written.mem.readSize .q (written.regs.get .rsp + 24#64 + BitVec.ofNat 64 (savedOffset i)) = _
    rw [outSP, ← saved_base, slotStable]
    exact frame_saved s call.live i
  · intro p _ notY notStack
    rw [outMem]
    exact (storeStable p notY).trans ((congrArg (fun m : Mem => m.read p) gate.memory).trans
      ((bodyStable p (Nat.le_trans (by decide) (outside_frame call p notStack))).trans
        (frame_immutable call p notStack)))

#print axioms run_call_correct
end AES128GHASH.X86_64
