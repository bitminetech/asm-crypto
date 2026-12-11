import Proofs.Ed25519PointMul.X86Output
import Proofs.Ed25519PointDouble.X86Return

namespace Crypto.Ed25519.PointMul.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg Event platformState)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register restored_status restored_live
  returnSlots releaseFrame release_step frame_saved_word frame_saved_memory savedBase savedOffset)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution DataGrants Replay fragment_replay entered_caller_state)
open Crypto.Ed25519.FePow.X86_64 (pops_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def returned (s : Cpu) : Cpu := run mulRestore s

structure ReturnTail {base : Val} (c : Call base) (s : Cpu) : Prop where
  pc : s.rip = base + 612#64
  text : loaded pointMulImage base s
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  status : s.regs.get .rax = 0#64
  link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, s.mem.readSize .q
    (c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = c.cpu.regs.get (savedReg i)

structure ReturnBoundary (initial input out : Cpu) : Prop where
  pc : out.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = initial.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = initial.regs.get (savedReg i)
  memory : out.mem = input.mem

attribute [local irreducible] restoredState

theorem ReturnTail.effect {base : Val} {c : Call base} {s : Cpu} (tail : ReturnTail c s) :
    ReturnBoundary c.cpu s (returned s) := by
  have link : s.regs.get .rsp + 392#64 + 48#64 = c.cpu.regs.get .rsp := by rw [tail.stack]; bv_omega
  have saved : s.regs.get .rsp + 392#64 = c.cpu.regs.get .rsp - 48#64 := by rw [tail.stack]; bv_omega
  have canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp + 392#64 + 48#64)) = true := by
    rw [link, tail.link]
    exact c.returnPC
  have endState : returned s = restoredState s 392#64 7 :=
    caller_leave_execution _ _ _ tail.live canonicalLink
  rw [endState]
  obtain ⟨stack, pc, memory⟩ := restored_stack_and_link s 392#64 7
  refine ⟨pc.trans (by rw [link, tail.link]), (restored_live _ _ _).trans tail.live,
    stack.trans (by rw [tail.stack]; bv_omega), (restored_status _ _ _).trans tail.status, ?_, memory⟩
  intro i
  rw [restored_register, saved]
  exact tail.saved i

private theorem ReturnTail.grants {base : Val} {c : Call base} {s : Cpu} (tail : ReturnTail c s) :
    DataGrants c.borrowed mulRestore s := by
  unfold mulRestore Crypto.HMACSHA256.X86_64.returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ tail.live]
  refine pops_granted returnSlots c.borrowed _ (by exact tail.live) (by decide +kernel) ?_
  intro i size p hit
  obtain ⟨j, small, rfl⟩ := hit
  change i < 7 at size
  change j < 8 at small
  have start : (releaseFrame s 392#64 7).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, tail.stack]
    bv_omega
  let p := (releaseFrame s 392#64 7).regs.get .rsp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j
  change canonical p = true ∧ c.borrowed.readable p
  dsimp only [p]
  rw [start]
  by_cases link : i = 6
  · subst i
    let p := c.cpu.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 j
    change canonical p = true ∧ c.borrowed.readable p
    dsimp only [p]
    rw [BitVec.sub_add_cancel]
    have here := caller_region_contains_offset _ c.returnFits j small
    have shared : shared base c.cpu ((returnRegion c.cpu).base + BitVec.ofNat 64 j) :=
      .inr (.inr (.inl here))
    exact ⟨c.addresses _ (.inl shared), c.returnRead _ here, .inl shared⟩
  · have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (1112 + 8 * i + j) := by
      unfold stackRegion
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr]
    have here := caller_region_contains_offset _ c.stackValid (1112 + 8 * i + j) (by
      change 1112 + 8 * i + j < 1160
      omega)
    exact ⟨c.addresses _ (.inr (.inl here)), c.stackRead _ here, .inr (.inl here)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem ReturnTail.returnText {base : Val} {c : Call base} {s : Cpu} (tail : ReturnTail c s) :
    loaded returnImage (base + 612#64) s := by
  intro j hj
  have shorter : Crypto.Keccak256.byteLength returnImage = 18 := by decide +kernel
  have whole : Crypto.Keccak256.byteLength pointMulImage = 630 := by decide +kernel
  have split : (pointMulImage.flatMap Array.toList) =
      ((pointMulImage.take 118).flatMap Array.toList) ++ (returnImage.flatMap Array.toList) := by
    rw [← List.flatMap_append, returnImage, List.take_append_drop]
  have prefixLen : ((pointMulImage.take 118).flatMap Array.toList).length = 612 := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, tail.text (612+j) (by omega), split]
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), prefixLen, Nat.add_sub_cancel_left]

theorem ReturnTail.path {base : Val} {c : Call base} {s : Cpu} (tail : ReturnTail c s) :
    ∃ events, Replay returnImage (base + 612#64) c.borrowed s mulRestore events (returned s) := by
  have live : (returned s).ms = none := tail.effect.live
  exact fragment_replay (off := 0) (ops := mulRestore) (by decide +kernel)
    (by simpa using tail.pc) tail.returnText
    (c.codeAuthority fun _ h => .inl (returnImage_inside base h)) tail.grants live

theorem returnTrace {base : Val} {c : Call base} {s : Cpu} (tail : ReturnTail c s) :
    ∃ events, NativePath base c.borrowed s events (returned s) ∧ events.length = 8 ∧
      events = Crypto.Ed25519.PublicKey.X86_64.observeScalarCode mulRestore s := by
  obtain ⟨ev, trace⟩ := tail.path
  refine ⟨ev, NativePath.ofReturn trace, trace.event_count.trans (by decide +kernel), ?_⟩
  have agrees {code : List Instr} {u v : Cpu} {events : List Event}
      (h : Replay returnImage (base + 612#64) c.borrowed u code events v)
      (shared : ∀ i ∈ code, ∀ w, Crypto.BlsFpNeg.X86_64.localAccesses w i =
        Crypto.Poly1305.X86_64.localAccesses w i) :
      events = Crypto.Ed25519.PublicKey.X86_64.observeScalarCode code u := by
    induction h with
    | nil => rfl
    | step _ _ _ seen _ _ ih =>
      rw [Crypto.Ed25519.PublicKey.X86_64.observeScalarCode, shared _ List.mem_cons_self, seen]
      exact congrArg (List.cons _) (ih (fun i has => shared i (List.mem_cons_of_mem _ has)))
  apply agrees trace
  intro i hi w
  simp only [mulRestore, Crypto.HMACSHA256.X86_64.returnCode,
    Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.popInstruction,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h <;> subst i <;> rfl

private theorem stackSaveByte {base : Val} (c : Call base) (off n : Nat)
    (fits : off+n < 48) :
    let p := c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 n
    (slice (stackRegion c.cpu) 1112 48).Contains p ∧ 384 ≤ (p - callerStack c.cpu 392#64).toNat := by
  let p := c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 n
  have addr : p = (slice (stackRegion c.cpu) 1112 48).base + BitVec.ofNat 64 (off+n) := by
    unfold p slice stackRegion
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  have delta : p - callerStack c.cpu 392#64 = BitVec.ofNat 64 (392 + off + n) := by
    unfold p callerStack
    simp only [BitVec.ofNat_add]
    bv_omega
  refine ⟨?_, ?_⟩
  · change (slice (stackRegion c.cpu) 1112 48).Contains p
    rw [addr]
    exact caller_region_contains_offset _ (Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stackValid
      (by change 1160 ≤ 1160; decide) (by decide)) _ fits
  · change 384 ≤ (p - callerStack c.cpu 392#64).toNat
    rw [delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem returnTail {base : Val} (c : Call base) {m s : Cpu} {events : List Event}
    (prefixRun : NativePath base c.borrowed c.cpu events m)
    (frame : ∀ p, ¬(roundScratch c.cpu).Contains p → m.mem.read p = (mulEntered c.cpu).mem.read p)
    (output : OutputResult c m s) : ReturnTail c s := by
  have ran := prefixRun.append output.path
  refine ⟨output.pc, (c.keepsText ran c.text).wrapper, output.live, output.stack, output.status, ?_, ?_⟩
  · apply Mem.readN_congr _ _ _ 8
    intro j hj
    have here := caller_region_contains_offset _ c.returnFits j hj
    exact ran.keepsNonWritable _ (c.sharedNotWritable (.inr (.inr (.inl here))))
  · intro i
    have slot : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := rfl
    conv => rhs; rw [← frame_saved_word .entry c.cpu i]
    rw [frame_saved_memory, ← slot]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    have bound : i.val < 6 := i.isLt
    have fit : (8 * (5 - i.val) + j : Nat) < 48 := by omega
    have h := stackSaveByte c (8 * (5 - i.val)) j fit
    have held := Crypto.Ed25519.PointEncode.ARM64.slice_inside c.stackValid
      (show 1112 + 48 ≤ (stackRegion c.cpu).bytes from by change 1160 ≤ 1160; decide)
      (by decide) _ h.1
    rw [output.frame _ (fun dest => c.stackOutput _ ⟨held, dest⟩), frame _ ?_]
    · exact (startReplay c).saved _ h.2
    · intro overlap
      exact c.sliceApart (a := 0) (al := 976) (b := 1112) (bl := 48)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨overlap, h.1⟩

structure SerialResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  result : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
    (pointAt out (outputRegion c.cpu).base) c.inputValid
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrow base c.cpu).protected p → ¬(borrow base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

theorem serialResult {base : Val} (c : Call base) :
    ∃ out events, NativePath base c.borrowed c.cpu events out ∧ events.length ≤ 878691 ∧ SerialResult c out ∧
      ∃ m s rounds, LoopTrace c 256 (mulEntered c.cpu) m rounds ∧
        s.rip = base + 612#64 ∧ s.ms = none ∧ s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64 ∧
        events = (entryEvents c.cpu ++ rounds) ++
          (outputEvents base (c.cpu.regs.get .rsp - 440#64) (outputRegion c.cpu).base ++
            Crypto.Ed25519.PublicKey.X86_64.observeScalarCode mulRestore s) := by
  obtain ⟨m, prior, loop⟩ := accumulate c
  obtain ⟨s, output⟩ := outputReplay c loop.path loop.finish
  have tail := returnTail c loop.path loop.frame output
  have boundary := tail.effect
  obtain ⟨rest, back, count, seen⟩ := returnTrace tail
  have path := loop.path.append (output.path.append back)
  have bytes : pointAt (returned s) (outputRegion c.cpu).base = pointAt m (accumulatorRegion c.cpu).base := by
    have same : pointAt (returned s) (outputRegion c.cpu).base = pointAt s (outputRegion c.cpu).base := by
      unfold pointAt
      rw [boundary.memory]
    exact same.trans output.bytes
  have result : Result (scalarAt c.cpu (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt (returned s) (outputRegion c.cpu).base) c.inputValid := by
    rw [bytes]
    exact loop.result
  obtain ⟨rounds, trace, priorEq⟩ := loop.trace
  refine ⟨returned s, _, path, ?_, ⟨result, boundary.pc, boundary.live, boundary.stack,
    boundary.status, boundary.saved, path.platform, ?_⟩, ⟨m, s, rounds, trace, output.pc, output.live, output.stack, ?_⟩⟩
  · have outCount : (outputEvents base (m.regs.get .rsp) (m.regs.get .rbx)).length = 33 := by
      rw [outputEvents, List.length_append, copyEvents_count]
      rfl
    rw [List.length_append, List.length_append, outCount, count]
    have n := loop.bound
    omega
  · intro p _ shared
    exact path.keepsNonWritable p (fun h => shared h.2)
  · rw [priorEq, seen, loop.finish.sp, loop.finish.dest]

#print axioms serialResult

end Crypto.Ed25519.PointMul.X86_64
