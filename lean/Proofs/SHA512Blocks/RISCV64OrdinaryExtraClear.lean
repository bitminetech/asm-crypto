import Proofs.SHA512Blocks.RISCV64OrdinaryFinalAdmission

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Poly1305.RISCV64 (Op execute execute_grants dataEvents aligned_add)
open Crypto.SHA512Block.RISCV64 (scalar SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText)

open Crypto.SHA512OneShot.RISCV64 (clearWord clearSetup clearPrefix clearPrefix_effect)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

structure ClearMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 114#64
  even : s.pc.toNat % 2 = 0
  start : s.reg 5#5 = 0#64
  limit : s.reg 6#5 = 112#64
  aligned : (s.reg 18#5).toNat % 8 = 0
  ram : RAMWindow (s.reg 18#5) 112
  write : ∀ j < 14, s.mem.canWrite (s.reg 18#5 + BitVec.ofNat 64 (8 * j)) 8 = true

private theorem clearAccess (s : CPU) :
    dataEvents clearWord s = [.write (s.reg 18#5 + s.reg 5#5) .double] := by
  simp (config := {decide := true}) [clearWord, dataEvents, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_comm]

private theorem prefixWrite (s : CPU) (n : Nat) (p : Addr) :
    (clearPrefix s n).mem.canWrite p 8 = s.mem.canWrite p 8 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_grants clearWord (clearPrefix s n) p 8).1.trans ih

set_option maxRecDepth 8192 in
private def clearWord_fromText {base : Addr} {s : CPU} (m : ClearMemory base s) (j : Fin 14)
    (text : CallerText image base imageBytes (clearPrefix s j.val)) :
    SegmentAccess clearWordImage clearWord (clearPrefix s j.val) (clearPrefix s (j.val+1)) := by
  let before := clearPrefix s j.val
  have point := clearPrefix_effect s m.start m.limit j.val (Nat.le_of_lt j.isLt)
  have pc : before.pc = s.pc := by
    rw [show before.pc = _ from point.cursor, if_neg (Nat.ne_of_lt j.isLt), BitVec.add_zero]
  have ar : before.reg 18#5 = s.reg 18#5 := point.regs _ (by decide) (by decide)
  have rewritten : dataEvents clearWord before = [.write (s.reg 18#5 + BitVec.ofNat 64 (8*j.val)) .double] := by
    rw [clearAccess, ar, point.index]
  have grants (a : Access) (present : a ∈ dataEvents clearWord before) :
      a.permitted before.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [rewritten, List.mem_singleton] at present
    subst a
    simp only [Access.permitted, Width.bytes, Access.span, Bool.and_eq_true, beq_iff_eq]
    have offset : (BitVec.ofNat 64 (8*j.val)).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨⟨aligned_add _ _ m.aligned offset, ?_⟩, m.ram.offset (k := 8*j.val) (size := 8)
      (by have := j.isLt; omega) (by decide)⟩
    exact (prefixWrite s j.val _).trans (m.write j.val j.isLt)
  have split : image.take 41 ++ clearWordImage ++ image.drop 45 = image := by decide +kernel
  exact segmentFromLoadedText base (image.take 41) clearWordImage (image.drop 45)
    clearWord (pc.trans m.pc) ((congrArg (fun p : Addr => p.toNat % 2) pc).trans m.even)
    (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (fun a h => (grants a h).1) (fun a h => (grants a h).2)

private theorem clearPrefix_text {base : Addr} {s : CPU} (m : ClearMemory base s) (n : Nat) (fits : n ≤ 14) :
    CallerText image base imageBytes (clearPrefix s n) := by
  induction n with
  | zero => exact m.text
  | succ n ih =>
    have text := ih (by omega)
    exact text.segment (clearWord_fromText m ⟨n, by omega⟩ text) (by decide +kernel) rfl


theorem ordinaryExtraReturn_borrowed {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) :
    BorrowedPhase c.memory.scope.protected c.view (extraReturned (chosenState c)) := by
  obtain ⟨a, first⟩ := ordinaryExtraDispatch_borrowed c long
  have right := c.scoped.preserved first.permissions
  have compressor := ordinaryExtraSubcall c long
  obtain ⟨b, second, _, _⟩ := compressor.publicTrace compressor right right ⟨rfl, fun _ _ => rfl⟩
  exact ⟨a ++ b, first.append second⟩

set_option maxRecDepth 16384 in
noncomputable def ordinaryExtraClearSetup {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) :
    SegmentAccess clearSetupImage clearSetup (extraReturned (chosenState c)) (clearStart (chosenState c)) := by
  let back := extraReturned (chosenState c)
  have code := c.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel)
    (by unfold imageBytes; omega) c.caller.code.finalCode
  have loaded : Nonempty (CallerText image (base + 464#64) imageBytes back) := by
    obtain ⟨_, path⟩ := ordinaryExtraReturn_borrowed c long
    exact ⟨code.native path⟩
  let text := Classical.choice loaded
  have pc : back.pc = base + 464#64 + 108#64 :=
    ((ordinaryExtraSubcall c long).abi.pc.trans (ordinaryExtraDispatch c long).link).trans (by rw [BitVec.add_assoc]; rfl)
  have even : back.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.add_assoc]
    exact forwardEven base 572 (by have := c.caller.imageAligned; omega) (by decide)
  have split : image.take 39 ++ clearSetupImage ++ image.drop 41 = image := by decide +kernel
  exact segmentFromLoadedText (base + 464#64) (image.take 39) clearSetupImage (image.drop 41) clearSetup
    pc even (by rw [split]; exact text.loaded) imageBytes text.ram text.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel) (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

open Crypto.RISCV64.SailPort (validPoly)
open Crypto.Poly1305.RISCV64 (checkFragment decodeChunk)
open Crypto.SHA512Block.RISCV64 (ScopedSeedPhase)

theorem ordinaryExtraClearStart_borrowed {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) :
    BorrowedPhase c.memory.scope.protected c.view (clearStart (chosenState c)) := by
  obtain ⟨a, front⟩ := ordinaryExtraReturn_borrowed c long
  have setup : ScopedSeedPhase c.memory.scope (extraReturned (chosenState c)) (clearStart (chosenState c)) :=
    ScopedSeedPhase.segment (ordinaryExtraClearSetup c long) clearSetup_checked.1 clearSetup_checked.2 clearSetup_decode
  obtain ⟨b, after⟩ := BorrowedPhase.fromSeed setup (c.scoped.preserved front.permissions)
  exact ⟨a ++ b, front.append after⟩

private theorem clearPrepared (s : CPU) :
    let out := execute clearSetup s
    out.pc = s.pc + 6#64 ∧ out.reg 5#5 = 0#64 ∧ out.reg 6#5 = 112#64 ∧ out.reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [clearSetup, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem extraPreservedBuffer (s : CPU) : (extraEntry s).reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [extraEntry, extraBuffers, passBuffersCode, extraDispatchCode, storeCount, pointCount,
    countDispatch, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ordinaryClearMemory {base : Addr} (c : Invocation base) (long : 112 ≤ c.message.bytes.size % 128) :
    ClearMemory (base + 464#64) (clearStart (chosenState c)) := by
  let s := chosenState c
  let back := extraReturned s
  let out := clearStart s
  have clear := clearPrepared back
  have result := (ordinaryExtraSubcall c long).abi
  have view := ordinarySelectedView c
  have dispatch := ordinaryExtraDispatch c long
  have pc : out.pc = base + 464#64 + 114#64 := by
    rw [show out.pc = _ from clear.1, show back.pc = _ from result.pc.trans dispatch.link, BitVec.add_assoc]
    simp only [BitVec.add_assoc]
    exact congrArg (base + ·) (show 572#64 + 6#64 = 464#64 + 114#64 from rfl)
  have buffer : out.reg 18#5 = c.memory.frame.base + 936#64 := by
    have origin := clear.2.2.2.trans ((result.saved 3).trans ((extraPreservedBuffer s).trans view.buffer))
    rw [show out.reg 18#5 = _ from origin]
    change c.view.reg 2#5 - 320#64 + 72#64 = c.view.reg 2#5 - 1184#64 + 936#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have rootAligned : c.memory.frame.base.toNat % 8 = 0 := by
    have aligned := c.caller.stackAligned
    change (c.view.reg 2#5 - 1184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    change (2^64 - 1184 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have ram := c.spanRAM c.memory.frame c.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := ordinaryExtraClearStart_borrowed c long
  have text := (c.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel)
    (by unfold imageBytes; omega) c.caller.code.finalCode).native path
  refine ⟨text, pc, ?_, clear.2.1, clear.2.2.1, ?_, ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]
    exact forwardEven base 578 (by have := c.caller.imageAligned; omega) (by decide)
  · rw [buffer]
    exact aligned_add _ _ rootAligned (by decide)
  · rw [buffer]
    exact ram.offset (k := 936) (size := 112) (by change 936 + 112 ≤ 1184; decide) (by decide)
  · intro j fits
    rw [buffer]
    change out.mem.allPerm (fun p => p.w && !p.x) _ 8 = true
    rw [allPerm_eq_of_perm path.permissions]
    let r := regionSlice c.memory.frame (936 + 8 * j) 8
    have extent : 936 + 8 * j + 8 ≤ c.memory.frame.bytes := by change 936 + 8 * j + 8 ≤ 1184; omega
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 936 = 936#64 from rfl, ← BitVec.ofNat_add]
    exact c.spanWrite r (regionSlice_valid _ _ _ c.caller.memory.frameValid extent)
      (fun p h => .inr (regionSlice_inside _ _ _ c.caller.memory.frameValid extent p h))

noncomputable def ordinaryExtraPlacement {base : Addr} (c : Invocation base)
    (long : 112 ≤ c.message.bytes.size % 128) : ExtraPlacement (chosenState c) :=
  let dispatch := ordinaryExtraDispatch c long
  let m := ordinaryClearMemory c long
  ⟨dispatch.buffers, dispatch.call, ordinaryExtraSubcall c long, ordinaryExtraClearSetup c long,
    fun i => clearWord_fromText m i (clearPrefix_text m i.val (Nat.le_of_lt i.isLt))⟩

open Crypto.SHA512OneShot.RISCV64 (clearSecondBlock clearSecondBlock_keeps)

theorem ordinaryLengthEntry_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (lengthSite (markEntry c) c.message.bytes.size) := by
  obtain ⟨first, chosen⟩ := ordinarySelected_borrowed c
  by_cases short : c.message.bytes.size % 128 < 112
  · rw [lengthSite, if_pos short]
    exact ⟨first, chosen⟩
  · rw [lengthSite, if_neg short]
    obtain ⟨tail, added⟩ := extraFinal_borrowed (ordinaryExtraPlacement c (Nat.le_of_not_gt short))
      (c.scoped.preserved chosen.permissions)
    exact ⟨first ++ tail, chosen.append added⟩

abbrev lengthEntry {base : Addr} (c : Invocation base) := lengthSite (markEntry c) c.message.bytes.size

structure LengthEntryGeometry {base : Addr} (c : Invocation base) : Prop where
  pc : (lengthEntry c).pc = base + 464#64 + 128#64
  context : (lengthEntry c).reg 8#5 = c.view.reg 2#5 - 320#64
  buffer : (lengthEntry c).reg 18#5 = c.view.reg 2#5 - 320#64 + 72#64
  stack : (lengthEntry c).reg 2#5 = c.view.reg 2#5 - 432#64
  output : (lengthEntry c).reg 9#5 = c.view.reg 11#5

private theorem extraFrameRegisters (s : CPU) :
    let core := extraEntry s
    core.reg 8#5 = s.reg 8#5 ∧ core.reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [extraEntry, extraBuffers, passBuffersCode, extraDispatchCode, storeCount, pointCount,
    countDispatch, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2600000 in
theorem ordinaryLengthGeometry {base : Addr} (c : Invocation base) : LengthEntryGeometry c := by
  let s := chosenState c
  let back := extraReturned s
  let length := c.message.bytes.size
  have view := ordinarySelectedView c
  by_cases short : length % 128 < 112
  · have same : lengthEntry c = s := if_pos short
    refine ⟨(congrArg CPU.pc same).trans (view.pc.trans (congrArg _ (if_pos short))), ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun u : CPU => u.reg 8#5) same).trans view.context
    · exact (congrArg (fun u : CPU => u.reg 18#5) same).trans view.buffer
    · exact (congrArg (fun u : CPU => u.reg 2#5) same).trans view.stack
    · exact (congrArg (fun u : CPU => u.reg 9#5) same).trans view.digest
  · have long := Nat.le_of_not_gt short
    have same : lengthEntry c = extraCleared s := if_neg short
    have dispatch := ordinaryExtraDispatch c long
    have result := (ordinaryExtraSubcall c long).abi
    have effect := clearSecondBlock back
    have regs := extraFrameRegisters s
    have leavePC : back.pc = base + 572#64 := result.pc.trans dispatch.link
    have pc : (extraCleared s).pc = base + 464#64 + 128#64 := by
      rw [show (extraCleared s).pc = _ from effect.1, leavePC, BitVec.add_assoc]
      simp only [BitVec.add_assoc]
      exact congrArg (base + ·) (show 572#64 + 20#64 = 464#64 + 128#64 from rfl)
    refine ⟨(congrArg CPU.pc same).trans pc, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun u : CPU => u.reg 8#5) same).trans
        ((clearSecondBlock_keeps back 8#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 1).trans (regs.1.trans view.context)))
    · exact (congrArg (fun u : CPU => u.reg 18#5) same).trans
        ((clearSecondBlock_keeps back 18#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 3).trans ((extraPreservedBuffer s).trans view.buffer)))
    · exact (congrArg (fun u : CPU => u.reg 2#5) same).trans
        ((clearSecondBlock_keeps back 2#5 (by decide) (by decide) (by decide)).trans
          (result.stack.trans dispatch.stack))
    · exact (congrArg (fun u : CPU => u.reg 9#5) same).trans
        ((clearSecondBlock_keeps back 9#5 (by decide) (by decide) (by decide)).trans
          ((result.saved 2).trans (regs.2.trans view.digest)))

end Crypto.SHA512Blocks.RISCV64.Caller
