import Proofs.KzgFrPow.ARMControlFrame
import Proofs.KzgFrInverse.ARMLatch

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.FrInverse.ARM64 (exponentAddress checkedBitFor scanLatch scan_latch examineBit)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted decodeAt fragment_replay)


structure ExponentMemory (s : State) (e : ExponentWords) : Prop where
  readable : ∀ i, i < 256 → s.mem.canRead (exponentAddress s i) 8 = true
  literal : ∀ i, i < 256 → s.mem.read64 (exponentAddress s i) = e.word (i / 64)

theorem ExponentMemory.keep {s t : State} {e : ExponentWords} (grant : ExponentMemory s e)
    (pointer : t.readReg64 .x20 = s.readReg64 .x20) (memory : t.mem = s.mem) : ExponentMemory t e := by
  constructor <;> intro i fits
  · simpa only [exponentAddress, pointer, memory] using grant.readable i fits
  · simpa only [exponentAddress, pointer, memory] using grant.literal i fits

def testedFor (e : ExponentWords) (site : BitSite) (s : State) (index : Nat) : State :=
  execute site.instruction (checkedBitFor e s index)

def skipRounds : Instr := .b 80

theorem skip_rounds_step (s : State) : execute skipRounds s = s.setPC (s.pc + 80#64) := rfl

private theorem skip_rounds_pure : PureOperation skipRounds where
  noAccess := by intro s; simp [skipRounds, dataAccesses]
  keepsMemory := by intro s; rw [skip_rounds_step]; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; cases s; rfl

theorem ControlFrame.trans {s t out : State} (a : ControlFrame s t) (b : ControlFrame t out) :
    ControlFrame s out :=
  ⟨b.pointer.trans a.pointer, b.exponent.trans a.exponent, b.stack.trans a.stack,
    b.memory.trans a.memory, b.status.trans a.status⟩

theorem ControlFrame.refl (s : State) : ControlFrame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

def examined (e : ExponentWords) (s : State) (i : Nat) := testedFor e .scan s i
def retested (e : ExponentWords) (s : State) (i : Nat) := runDecoded scanLatch (examined e s i)
def zeroExit (e : ExponentWords) (s : State) := execute skipRounds (retested e s 0)

def scanFor (e : ExponentWords) : Nat → State → State
  | 0, s => s
  | i + 1, s =>
    if e.value.testBit i then examined e s i
    else if i = 0 then zeroExit e s else scanFor e i (retested e s i)

def scanForEvents (e : ExponentWords) : Nat → State → List InstructionObservation
  | 0, _ => []
  | i + 1, s =>
    let test := decodedEvents (examineBit ++ [BitSite.scan.instruction]) s
    if e.value.testBit i then test
    else
      let compared := test ++ decodedEvents scanLatch (examined e s i)
      if i = 0 then compared ++ [instructionObservation skipRounds (retested e s i)]
      else compared ++ scanForEvents e i (retested e s i)

theorem skipped_to_output {base : Word} {s : State} (pc : s.pc = base + 0x78#64)
    (loaded : (imageAt base .power).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation skipRounds s] (execute skipRounds s) ∧
      (execute skipRounds s).pc = base + 0xc8#64 ∧ ControlFrame s (execute skipRounds s) := by
  have fetched : decodeAt powerImage 0x78 = some skipRounds := by decide +kernel
  have next : (execute skipRounds s).status = .Running := by rw [skip_rounds_step]; exact live
  refine ⟨pure_fetched skip_rounds_pure pc (by decide) fetched loaded live next, ?_, ?_⟩
  · rw [skip_rounds_step]
    change s.pc + 80#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [skip_rounds_step]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure SearchResult (base : Word) (e : ExponentWords) (s out : State) (bits : Nat) : Prop where
  path : LinkedExecution (imageAt base) s (scanForEvents e bits s) out
  frame : ControlFrame s out
  location : out.pc = base + (if rounds e.value bits = 0 then 0xc8#64 else 0x7c#64)
  counter : 0 < rounds e.value bits → out.readReg64 .x21 = BitVec.ofNat 64 (rounds e.value bits - 1)

theorem scan_test {base : Word} {e : ExponentWords} {s : State} (i : Fin 256)
    (pc : s.pc = base + 0x60#64) (loaded : (imageAt base .power).CodeLoaded s.mem)
    (grant : ExponentMemory s e) (live : s.status = .Running)
    (count : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    LinkedExecution (imageAt base) s (decodedEvents (examineBit ++ [BitSite.scan.instruction]) s) (examined e s i.val) ∧
      (examined e s i.val).pc = base + (if e.value.testBit i.val then 0x7c#64 else 0x70#64) ∧
      ControlFrame s (examined e s i.val) ∧ (examined e s i.val).readReg64 .x21 = BitVec.ofNat 64 i.val := by
  have viewed := BitSite.scan.path_trace_for e pc loaded i.isLt count (grant.readable _ i.isLt)
    (grant.literal _ i.isLt) live
  have frame := BitSite.scan.frame_for e s i.val
  refine ⟨viewed.1, ?_, frame.1, frame.2.trans count⟩
  have after : (examined e s i.val).pc = BitSite.scan.next s.pc (e.value.testBit i.val) := viewed.2.1
  rw [after, pc, BitSite.next, BitVec.add_assoc]
  cases e.value.testBit i.val <;> rfl

theorem scan_decrement {base : Word} {s : State} (i : Fin 256)
    (pc : s.pc = base + 0x70#64) (loaded : (imageAt base .power).CodeLoaded s.mem)
    (live : s.status = .Running) (count : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let out := runDecoded scanLatch s
    LinkedExecution (imageAt base) s (decodedEvents scanLatch s) out ∧
      out.pc = base + (if i.val = 0 then 0x78#64 else 0x60#64) ∧
      ControlFrame s out ∧ (0 < i.val → out.readReg64 .x21 = BitVec.ofNat 64 (i.val - 1)) := by
  let out := runDecoded scanLatch s
  obtain ⟨after, index, _, active⟩ := scan_latch s i count
  have next : out.status = .Running := active.trans live
  obtain ⟨events, path⟩ := fragment_replay scan_latch_fetched pc loaded next
  have trace := replay_linked (imageAt := imageAt base) (routine := Image.power) path
    (checkStraightLine_permitted scan_latch_fetched)
  rw [path.decoded_events] at trace
  refine ⟨trace, ?_, latch_frame s 20#64, ?_⟩
  · change out.pc = _ at after
    by_cases nonzero : i.val = 0
    · rw [after, if_neg (by omega : ¬0 < i.val), if_pos nonzero, pc, BitVec.add_assoc]
      rfl
    · rw [after, if_pos (by omega : 0 < i.val), if_neg nonzero, pc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_assoc]
      rfl
  · intro positive
    change out.readReg64 .x21 = _ at index
    rw [index, count]
    have parts : i.val - 1 + 1 = i.val := by omega
    rw [← parts, BitVec.ofNat_add, BitVec.add_sub_cancel]
    rw [parts]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem scan_for {base : Word} (e : ExponentWords) (s : State) (n : Nat) (bounded : n < 256)
    (pc : s.pc = base + 0x60#64) (loaded : (imageAt base .power).CodeLoaded s.mem)
    (grant : ExponentMemory s e) (live : s.status = .Running) (count : s.readReg64 .x21 = BitVec.ofNat 64 n) :
    SearchResult base e s (scanFor e (n + 1) s) (n + 1) := by
  induction n generalizing s with
  | zero =>
    let first := examined e s 0
    obtain ⟨path, pos, frame, counter⟩ := scan_test ⟨0, by decide⟩ pc loaded grant live count
    cases bit : e.value.testBit 0
    · have latchPC : first.pc = base + 0x70#64 := by
        change first.pc = _ at pos
        simpa only [bit, Bool.false_eq_true, if_false] using pos
      have nextCode := path.keeps_code loaded
      obtain ⟨latch, latchPos, preserving, _⟩ := scan_decrement ⟨0, by decide⟩ latchPC nextCode (frame.status.trans live) counter
      have jumpPC : (retested e s 0).pc = base + 0x78#64 := latchPos
      obtain ⟨jump, result, rest⟩ := skipped_to_output jumpPC (latch.keeps_code nextCode)
        (preserving.status.trans (frame.status.trans live))
      have code := (path.append latch).append jump
      have found : scanFor e (0 + 1) s = zeroExit e s := by
        rw [scanFor, if_neg (by simp [bit]), if_pos rfl]
      have zero : rounds e.value (0 + 1) = 0 := by rw [rounds, if_neg (by simp [bit])]; rfl
      rw [found]
      refine ⟨?_, ControlFrame.trans (ControlFrame.trans frame preserving) rest, ?_, ?_⟩
      · rw [scanForEvents, if_neg (by simp [bit]), if_pos rfl]
        exact code
      · rw [zero, if_pos rfl]
        exact result
      · rw [zero]
        omega
    · have found : scanFor e (0 + 1) s = examined e s 0 := by rw [scanFor, if_pos bit]
      have one : rounds e.value (0 + 1) = 1 := by rw [rounds, if_pos bit]
      rw [found]
      refine ⟨?_, frame, ?_, ?_⟩
      · rw [scanForEvents, if_pos bit]
        exact path
      · rw [one, if_neg (by decide : (1 : Nat) ≠ 0)]
        simpa only [bit, if_true] using pos
      · rw [one]
        exact fun _ => counter
  | succ n ih =>
    let first := examined e s (n + 1)
    let back := retested e s (n + 1)
    let index : Fin 256 := ⟨n + 1, bounded⟩
    obtain ⟨path, pos, frame, counter⟩ := scan_test index pc loaded grant live count
    cases bit : e.value.testBit (n + 1)
    · have latchPC : first.pc = base + 0x70#64 := by
        change first.pc = base + (if e.value.testBit (n + 1) then 0x7c#64 else 0x70#64) at pos
        simpa only [bit, Bool.false_eq_true, if_false] using pos
      have nextCode := path.keeps_code loaded
      obtain ⟨latch, restart, preserving, nextCount⟩ := scan_decrement index latchPC nextCode (frame.status.trans live) counter
      have ready : back.pc = base + 0x60#64 := by simpa [index] using restart
      have idx : back.readReg64 .x21 = BitVec.ofNat 64 n := nextCount (by simp [index])
      have retained := ControlFrame.trans frame preserving
      have next := ih back (by omega) ready (latch.keeps_code nextCode) (grant.keep retained.exponent retained.memory)
        (retained.status.trans live) idx
      have skip : e.value.testBit (n + 1) ≠ true := by simp [bit]
      have nonzero : n + 1 ≠ 0 := by omega
      have found : scanFor e (n + 1 + 1) s = scanFor e (n + 1) back := by
        rw [scanFor, if_neg skip, if_neg nonzero]
      have more : rounds e.value (n + 1 + 1) = rounds e.value (n + 1) := by
        rw [rounds, if_neg skip]
      rw [found]
      refine ⟨?_, ControlFrame.trans retained next.frame, ?_, ?_⟩
      · rw [scanForEvents, if_neg skip, if_neg nonzero]
        exact (path.append latch).append next.path
      · rw [more]
        exact next.location
      · rw [more]
        exact next.counter
    · have claimed : first.pc = base + 0x7c#64 := by
        change first.pc = base + (if e.value.testBit (n + 1) then 0x7c#64 else 0x70#64) at pos
        simpa only [bit, if_true] using pos
      have found : scanFor e (n + 1 + 1) s = first := by rw [scanFor, if_pos bit]
      have more : rounds e.value (n + 1 + 1) = n + 1 + 1 := by rw [rounds, if_pos bit]
      rw [found]
      refine ⟨?_, frame, ?_, ?_⟩
      · rw [scanForEvents, if_pos bit]
        exact path
      · rw [more, if_neg (by omega : n + 1 + 1 ≠ 0)]
        exact claimed
      · rw [more]
        exact fun _ => counter

end Crypto.Kzg.FrPow.ARM64
