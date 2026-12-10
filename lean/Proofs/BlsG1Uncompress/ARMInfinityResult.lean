import Proofs.BlsG1Uncompress.ARMInfinityPath
import Proofs.BlsG1Uncompress.ARMInfinityZero
import Proofs.BlsG1Uncompress.ARMExit
import Proofs.BlsG1Uncompress.ARMRejectHeader

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg (ofLE_words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)

private def OneSite.infinityOffset : OneSite → Nat
  | .infinityX => 0
  | .infinityY => 48
  | .finiteZ => 96

private theorem output_is_writable {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (offset : Nat) (fits : offset + 48 ≤ 144) :
    ∀ p, (outputCoordinate c.cpu offset).Contains p → s.mem.canWrite p 1 = true :=
  fun p h => ctx.write p (c.writeOutput p (regionSlice_inside _ offset 48 c.outputValid fits p h))

private theorem output_valid {base : Address} (c : Invocation base) (offset : Nat) (fits : offset + 48 ≤ 144) :
    (outputCoordinate c.cpu offset).Valid :=
  regionSlice_valid _ offset 48 c.outputValid fits

private theorem one_on_output {base : Address} (c : Invocation base) {s : State}
    (site : OneSite) (external : site ≠ .finiteZ)
    (cur : Cursor base c.cpu s site.offset) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s
        (copyOneEvents s.pc s.sp (literalArea base .one).base (outputCoordinate c.cpu site.infinityOffset).base) out ∧
      StoredOne base c.cpu s out site (outputCoordinate c.cpu site.infinityOffset) := by
  have dst : copiedRegion (site.dest s) 6 = outputCoordinate c.cpu site.infinityOffset := by
    cases site with
    | finiteZ => exact False.elim (external rfl)
    | infinityX =>
      change (⟨s.readReg64 .x20 + 0#64, 48⟩ : Region) = ⟨(output c.cpu).base + 0#64, 48⟩
      rw [cur.outputPointer]
    | infinityY =>
      change (⟨s.readReg64 .x20 + 48#64, 48⟩ : Region) = ⟨(output c.cpu).base + 48#64, 48⟩
      rw [cur.outputPointer]
  have fits : site.infinityOffset + 48 ≤ 144 := by cases site <;> decide
  have separate : (outputCoordinate c.cpu site.infinityOffset).Disjoint (literalArea base .one) := fun p ⟨h,k⟩ =>
    c.separated p (.inl (regionSlice_inside _ site.infinityOffset 48 c.outputValid fits p h))
      (.inr (.inr ⟨.one, k⟩))
  obtain ⟨out, path, result⟩ := store_one_traced c site cur ctx _ dst (output_valid c _ fits)
    separate (output_is_writable c ctx _ fits)
  have pos := congrArg Region.base dst
  change site.dest s = (outputCoordinate c.cpu site.infinityOffset).base at pos
  rw [pos] at path
  exact ⟨out, path, result⟩

private theorem Context.advance_output {base : Address} (c : Invocation base) {s t : State}
    {events : List Crypto.ARM64.Imported.InstructionObservation}
    (ctx : Context base c.cpu s) (path : LinkedExecution (imageAt base) s events t)
    (frame : ∀ p, ¬(output c.cpu).Contains p → t.mem.cells p = s.mem.cells p) : Context base c.cpu t :=
  ctx.advance path
    (fun p h => frame p (fun hit => c.separated p (.inl hit) (.inl h)))
    (fun p ⟨kind, h⟩ => frame p (fun hit => c.separated p (.inl hit) (.inr (.inr ⟨kind, h⟩))))

private theorem Context.advance_coord {base : Address} (c : Invocation base) {s t : State}
    {events : List Crypto.ARM64.Imported.InstructionObservation}
    (ctx : Context base c.cpu s) (path : LinkedExecution (imageAt base) s events t)
    (off : Nat) (fits : off + 48 ≤ 144)
    (kept : ∀ p, ¬(outputCoordinate c.cpu off).Contains p → t.mem.cells p = s.mem.cells p) :
    Context base c.cpu t :=
  ctx.advance_output c path (fun p away => kept p (fun h => away (regionSlice_inside _ off 48 c.outputValid fits p h)))

private def skipToReturn : Instr := .b 0x140

private theorem skip_pure : PureOperation skipToReturn where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; cases s; rfl

private theorem skip_checked : decodeAt (routineImage arm64Instructions) 0xd0 = some skipToReturn := by decide +kernel

private def skipEvents (base sp : Address) : List InstructionObservation :=
  [⟨base + 0xd0, base + 0x210, sp, sp, []⟩]

private theorem skip_to_return {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0xd0) (ctx : Context base c.cpu s) :
    ∃ out, LinkedExecution (imageAt base) s (skipEvents base (workingStack c.cpu)) out ∧
      Cursor base c.cpu out ExitLane.success.offset ∧ out.mem = s.mem := by
  let out := execute skipToReturn s
  have effect : out = s.setPC (s.pc + 0x140) := rfl
  have live : out.status = .Running := by rw [effect]; exact cur.live
  have path := wrapper_step (Operation.pure skip_pure) cur.pc (by decide) skip_checked (ctx.loaded .wrapper) cur.live live
  have pc : out.pc = base + BitVec.ofNat 64 ExitLane.success.offset := by
    rw [effect]
    change s.pc + 0x140 = _
    rw [cur.pc, BitVec.add_assoc]
    rfl
  have events : [instructionObservation skipToReturn s] = skipEvents base (workingStack c.cpu) := by
    change ([⟨s.pc, out.pc, s.sp, out.sp, []⟩] : List InstructionObservation) = _
    have stack : out.sp = s.sp := by rw [effect]; rfl
    rw [pc, stack, cur.pc, cur.stack]
    rfl
  refine ⟨out, events ▸ path, ⟨pc, ?_, ?_, ?_, ?_, live⟩, ?_⟩ <;> rw [effect]
  all_goals first | exact cur.stack | exact cur.inputPointer | exact cur.outputPointer | exact cur.header | rfl

structure InfinityResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  xBytes : (readWords out.mem (output c.cpu).base).bytes = toLE 48 (2 ^ 384 % modulus)
  yBytes : (readWords out.mem ((output c.cpu).base + 48#64)).bytes = toLE 48 (2 ^ 384 % modulus)
  zBytes : (readWords out.mem ((output c.cpu).base + 96#64)).bytes = toLE 48 0
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def infinityPublishEvents (base : Address) (s : State) : List InstructionObservation :=
  let sp := workingStack s
  let one := (literalArea base .one).base
  (copyOneEvents (base + 0x78) sp one (outputCoordinate s 0).base ++
    copyOneEvents (base + 0x9c) sp one (outputCoordinate s 48).base ++
    zeroCoordinateEvents (base + 0xc0) sp (outputCoordinate s 96).base ++
    skipEvents base sp) ++ returnEvents (base + 0x210) sp (s.readReg64 .lr)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5400000 in
theorem accept_infinity_traced {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (infinity : (wireHeader c.cpu).getLsbD 6 = true)
    (valid : validInfinity c.cpu) :
    ∃ out, LinkedExecution (imageAt base) c.cpu
        ((infinityEntryEvents base c.cpu ++ infinityRouteEvents base c.cpu) ++ infinityPublishEvents base c.cpu) out ∧
      InfinityResult c out := by
  obtain ⟨entry, dispatched, initial⟩ := dispatch_infinity_traced c compressed infinity
  have enter := initial.cursor
  rw [infinityOffset, if_pos valid] at enter
  obtain ⟨xState, putX, x⟩ := one_on_output c .infinityX (by intro impossible; cases impossible) enter initial.context
  have afterX := initial.context.advance_coord c putX 0 (by decide) x.frame
  obtain ⟨yState, putY, y⟩ := one_on_output c .infinityY (by intro impossible; cases impossible) x.cursor afterX
  have afterY := afterX.advance_coord c putY 48 (by decide) y.frame
  obtain ⟨zState, putZ, z⟩ := zero_infinity_traced c y.cursor afterY
  have afterZ := afterY.advance_coord c putZ 96 (by decide) z.frame
  obtain ⟨epilogue, jump, next, same⟩ := skip_to_return c z.cursor afterZ
  have endCtx := afterZ.advance jump
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) same)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) same)
  have keeps (p : Address) (away : ¬(output c.cpu).Contains p) : zState.mem.cells p = entry.mem.cells p :=
    (z.frame p (fun h => away (regionSlice_inside _ 96 48 c.outputValid (by change 96+48 ≤ 144; decide) p h))).trans
      ((y.frame p (fun h => away (regionSlice_inside _ 48 48 c.outputValid (by change 48+48 ≤ 144; decide) p h))).trans
        (x.frame p (fun h => away (regionSlice_inside _ 0 48 c.outputValid (by change 0+48 ≤ 144; decide) p h))))
  obtain ⟨leave, done⟩ := exit_call_traced c .success next endCtx (fun p h => by
    rw [same, keeps p (fun hit => c.stackOutput p ⟨local_inside c 1344 96 (by decide) h, hit⟩), initial.memory])
  have xKept : readWords zState.mem (outputCoordinate c.cpu 0).base =
      readWords xState.mem (outputCoordinate c.cpu 0).base := by
    apply words_of_same_cells _ (output_valid c 0 (by decide)) (Nat.le_refl 48)
    intro p h
    exact (z.frame p (fun hit => regionSlices_disjoint (output c.cpu) 0 48 96 48 c.outputValid
      (by decide) (by decide : 96 + 48 ≤ 144) p ⟨h, hit⟩)).trans
      (y.frame p (fun hit => regionSlices_disjoint (output c.cpu) 0 48 48 48 c.outputValid
        (by decide) (by decide : 48 + 48 ≤ 144) p ⟨h, hit⟩))
  have yKept : readWords zState.mem (outputCoordinate c.cpu 48).base =
      readWords yState.mem (outputCoordinate c.cpu 48).base := by
    apply words_of_same_cells _ (output_valid c 48 (by decide)) (Nat.le_refl 48)
    intro p h
    exact z.frame p (fun hit => regionSlices_disjoint (output c.cpu) 48 48 96 48 c.outputValid
      (by decide) (by decide : 96 + 48 ≤ 144) p ⟨h, hit⟩)
  have publish := (((putX.append putY).append putZ).append jump).append leave
  rw [enter.pc, enter.stack, x.cursor.pc, x.cursor.stack, y.cursor.pc, y.cursor.stack, next.pc, next.stack] at publish
  refine ⟨_, dispatched.append publish, ⟨done.value, done.pc, done.stack, done.saved, done.live, ?_, ?_, ?_, ?_⟩⟩
  · have start : (outputCoordinate c.cpu 0).base = (output c.cpu).base := BitVec.add_zero _
    have value := x.value
    change (readWords xState.mem (outputCoordinate c.cpu 0).base).value = _ at value
    rw [done.memory, same, ← start, xKept, ← toLE_ofLE (readWords xState.mem _).bytes, ofLE_words, value]
  · change (readWords _ (outputCoordinate c.cpu 48).base).bytes = _
    have value := y.value
    change (readWords yState.mem (outputCoordinate c.cpu 48).base).value = _ at value
    rw [done.memory, same, yKept, ← toLE_ofLE (readWords yState.mem _).bytes, ofLE_words, value]
  · rw [done.memory, same, z.zero]
  · intro p outside outArea
    rw [done.memory, same, keeps p outArea, initial.memory]
    exact saved_exterior c p outside

theorem accept_infinity {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (infinity : (wireHeader c.cpu).getLsbD 6 = true)
    (valid : validInfinity c.cpu) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ InfinityResult c out := by
  obtain ⟨out, path, result⟩ := accept_infinity_traced c compressed infinity valid
  exact ⟨out, _, path, result⟩

theorem reject_infinity {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (infinity : (wireHeader c.cpu).getLsbD 6 = true)
    (invalid : ¬validInfinity c.cpu) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ RejectedHeader c out := by
  obtain ⟨entry, _, dispatched, initial⟩ := dispatch_infinity c compressed infinity
  have cursor := initial.cursor
  rw [infinityOffset, if_neg invalid] at cursor
  obtain ⟨_, leave, done⟩ := exit_call c .failure cursor initial.context (fun p _ => by rw [initial.memory])
  refine ⟨_, _, dispatched.append leave, ⟨done.value, done.pc, done.stack, done.saved, done.live, ?_⟩⟩
  intro p outside
  rw [done.memory, initial.memory]
  exact saved_exterior c p outside

end Crypto.BlsG1Uncompress.ARM64
