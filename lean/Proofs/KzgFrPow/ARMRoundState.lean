import Proofs.KzgFrPow.ARMRoundMemory
import Proofs.KzgFrPow.ARMScan
import Proofs.KzgFrPow.ARMCopySquare

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside)
open Crypto.Kzg.FrInverse.ARM64 (exponentAddress write_read_other write_limbs_other)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

def exponentBuffer (s : State) : Region := ⟨s.readReg64 .x20, 32⟩

structure RoundState (base : Word) (e : ExponentWords) (s : State) : Prop where
  memory : RoundMemory base s
  exponent : ExponentMemory s e
  exponentExtent : (exponentBuffer s).Valid
  exponentSeparate : (activeScratch s).Disjoint (exponentBuffer s)
  aligned : s.spAligned = true
  live : s.status = .Running
  code : (imageAt base .power).CodeLoaded s.mem
  child : (imageAt base .product).CodeLoaded s.mem

theorem RoundState.keep {base : Word} {e : ExponentWords} {s t : State} (r : RoundState base e s)
    (frame : ControlFrame s t) : RoundState base e t := by
  have sp : activeScratch t = activeScratch s := by simp only [activeScratch, frame.stack]
  have exp : exponentBuffer t = exponentBuffer s := by simp only [exponentBuffer, frame.exponent]
  exact ⟨r.memory.keep frame.stack frame.memory, r.exponent.keep frame.exponent frame.memory,
    exp.symm ▸ r.exponentExtent, sp.symm ▸ exp.symm ▸ r.exponentSeparate,
    by simpa [State.spAligned, frame.stack] using r.aligned,
    frame.status.trans r.live, frame.memory.symm ▸ r.code, frame.memory.symm ▸ r.child⟩

theorem RoundState.writeSlot {base : Word} {e : ExponentWords} {s t : State} (r : RoundState base e s)
    (off : Nat) (fit : off + 32 ≤ 96) (words : Words) (sp : t.sp = s.sp)
    (ep : t.readReg64 .x20 = s.readReg64 .x20) (live : t.status = .Running)
    (memory : t.mem = writeLimbs s.mem (slot s off).base words)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) s events t) :
    RoundState base e t := by
  have work : activeScratch t = activeScratch s := by simp only [activeScratch, sp]
  have exp : exponentBuffer t = exponentBuffer s := by simp only [exponentBuffer, ep]
  have apart : (slot s off).Disjoint (exponentBuffer s) :=
    disjoint_subsets r.exponentSeparate (fun p hit => regionSlice_inside _ _ _ r.memory.locals fit p hit) (fun _ hit => hit)
  have retained : ExponentMemory t e := by
    constructor
    · intro index fits
      rw [memory, exponentAddress, ep]
      exact writeWords_canRead _ _ _ _ _ _ (r.exponent.readable index fits)
    · intro index fits
      rw [memory, exponentAddress, ep]
      have width : 8 * (index / 64) + 8 ≤ (exponentBuffer s).bytes := by
        change 8 * (index / 64) + 8 ≤ 32
        omega
      exact (write_read_other _ _ _ _ rfl (r.memory.valid off fit) r.exponentExtent apart _ width).trans
        (r.exponent.literal index fits)
  exact ⟨r.memory.writeSlot off fit words sp memory, retained, exp.symm ▸ r.exponentExtent,
    work.symm ▸ exp.symm ▸ r.exponentSeparate, by simpa [State.spAligned, sp] using r.aligned,
    live, path.keeps_code r.code, path.keeps_code r.child⟩

theorem RoundMemory.slot_frame {base : Word} {s : State} (r : RoundMemory base s)
    (off : Nat) (fit : off + 32 ≤ 96) (words : Words) (address : Word)
    (outside : ¬(activeScratch s).Contains address) :
    (writeLimbs s.mem (slot s off).base words).cells address = s.mem.cells address := by
  have outsideSlot : ¬(slot s off).Contains address :=
    fun hit => outside (regionSlice_inside _ _ _ r.locals fit _ hit)
  have delta := caller_outside_delta _ (r.valid off fit) _ outsideSlot
  exact writeWords_outside _ _ _ _ _ delta

theorem RoundState.otherSlot {base : Word} {e : ExponentWords} {s t : State}
    (r : RoundState base e s) (off readOff : Nat) (fits : off + 32 ≤ 96) (readFits : readOff + 32 ≤ 96)
    (separate : (slot s off).Disjoint (slot s readOff)) (words : Words) (sp : t.sp = s.sp)
    (memory : t.mem = writeLimbs s.mem (slot s off).base words) :
    readLimbs t.mem (slot t readOff).base = readLimbs s.mem (slot s readOff).base := by
  have addr : slot t readOff = slot s readOff := by simp only [slot, activeScratch, sp]
  rw [addr, memory]
  exact write_limbs_other _ _ _ _ rfl (r.memory.valid off fits) (r.memory.valid readOff readFits)
    separate (by exact Nat.le_refl _)


structure WrittenStep (base : Word) (e : ExponentWords) (s t : State) (offset : Nat) where
  events : List InstructionObservation
  path : LinkedExecution (imageAt base) s events t
  memory : ∃ words, t.mem = writeLimbs s.mem (slot s offset).base words
  state : RoundState base e t
  sp : t.sp = s.sp
  dest : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  index : t.readReg64 .x21 = s.readReg64 .x21
  frame : ∀ a, ¬(activeScratch s).Contains a → t.mem.cells a = s.mem.cells a

theorem Product.step {base : Word} {e : ExponentWords} {s : State} (p : Product)
    (r : RoundState base e s) (pc : s.pc = base + BitVec.ofNat 64 p.prepareOffset)
    (canonical : (readLimbs s.mem (right p s).base).value < Crypto.Kzg.FrSub.modulus) :
    ∃ step : WrittenStep base e s (p.result s) p.outputOffset.toNat,
      step.events.length = 223 ∧
      (p.result s).pc = s.pc + 16#64 ∧
      (readLimbs (p.result s).mem (output p (p.result s)).base).value =
        Crypto.Kzg.FrMul.referenceValue (readLimbs s.mem (left p s).base).value
          (readLimbs s.mem (right p s).base).value := by
  let t := p.result s
  have operands := p.operands r.memory pc canonical
  obtain ⟨_, _, _, done, status, sp, _, kept⟩ := p.serial_product s base pc operands
  obtain ⟨prep, body, entryPath, childPath, path⟩ := p.linked_product_events pc r.code r.child r.live operands
  obtain ⟨⟨words, memory⟩, _, value⟩ := p.result_memory r.memory pc canonical
  have dest : t.readReg64 .x19 = s.readReg64 .x19 := kept 0
  have exp : t.readReg64 .x20 = s.readReg64 .x20 := kept 1
  have idx : t.readReg64 .x21 = s.readReg64 .x21 := kept 2
  have fits : p.outputOffset.toNat + 32 ≤ 96 := by cases p <;> decide
  have advance := r.writeSlot _ fits words sp exp (status.trans r.live) memory path
  refine ⟨⟨_, path, ⟨words, memory⟩, advance, sp, dest, exp, idx, ?_⟩, ?_, done, value⟩
  · intro a beyond
    rw [memory]
    exact r.memory.slot_frame _ fits words a beyond
  · have count : p.prepare.length = 3 := by cases p <;> rfl
    simp only [List.length_append, List.length_singleton, entryPath.event_count, childPath.event_count,
      Crypto.Kzg.FrMul.ARM64.verified_code.1, count]

theorem copy_square_step {base : Word} {e : ExponentWords} {s : State} (r : RoundState base e s)
    (pc : s.pc = base + 0xb0#64) :
    ∃ step : WrittenStep base e s (squareCopied s) 0,
      step.events.length = 4 ∧ (squareCopied s).pc = base + 0xc0#64 :=
  by
    have reads : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.sp + 64#64) :=
      r.memory.readable 64 (by decide)
    have writes : Crypto.P256.ModAdd.ARM64.WriteBlock s.mem s.sp := by
      simpa only [slot, activeScratch, Crypto.HMACSHA256.regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] using r.memory.writable 0 (by decide)
    have effect := copy_square s r.aligned reads writes
    have stop : (runDecoded copySquare s).status = .Running :=
      (congrArg State.status effect).trans r.live
    obtain ⟨events, replay⟩ := Crypto.Poly1305.ARM64.fragment_replay copy_square_fetched pc r.code stop
    have path := Crypto.ARM64.Linked.replay_linked (imageAt := imageAt base) (routine := Image.power) replay
      (Crypto.Poly1305.ARM64.checkStraightLine_permitted copy_square_fetched)
    rw [effect] at path
    have memory : (squareCopied s).mem = writeLimbs s.mem (slot s 0).base (squareWords s) := by
      change writeLimbs s.mem s.sp _ = writeLimbs s.mem (s.sp + 0#64) _
      rw [BitVec.add_zero]
    have advance := r.writeSlot (t := squareCopied s) 0 (by decide) (squareWords s) rfl rfl r.live memory path
    refine ⟨⟨events, path, ⟨squareWords s, memory⟩, advance, rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_⟩
    · intro p outside
      rw [memory]
      exact r.memory.slot_frame 0 (by decide) _ p outside
    · exact replay.event_count
    · change s.pc + 16#64 = _
      rw [pc, BitVec.add_assoc]
      rfl

end Crypto.Kzg.FrPow.ARM64
