import Proofs.SHA512Blocks.X86OrdinaryFinalGeometry

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText observedDataGrants)

def digestCallOffset (extra : Bool) : Nat := if extra then 90 else 163
def digestBufferOffset (extra : Bool) : Nat := if extra then 73 else 146
def digestDisplacement (extra : Bool) : Val := if extra then 193#64 else 120#64

def digestBuffers (s : Cpu) := run (finalCompressArgs.take 2) s
def digestArgs (s : Cpu) := shortCall (digestBuffers s)
def digestCore (extra : Bool) (s : Cpu) := step (seedCall (digestDisplacement extra)) (digestArgs s)

private theorem digestBufferChecked (extra : Bool) :
    checkedFragment seedDecode final (digestBufferOffset extra) (finalCompressArgs.take 2) = true := by
  cases extra <;> decide +kernel

private theorem digestCountChecked (extra : Bool) :
    checkedFragment seedDecode final (digestBufferOffset extra + 6) shortArgs = true := by
  cases extra <;> decide +kernel

theorem digestCallChecked (extra : Bool) :
    decodeAt seedDecode final (digestCallOffset extra) = some (seedCall (digestDisplacement extra)) := by
  cases extra <;> decide +kernel

private theorem digestTarget (extra : Bool) (base : Val) :
    base + 496#64 + BitVec.ofNat 64 (digestCallOffset extra) + 5#64 + digestDisplacement extra = base + 784#64 := by
  cases extra <;> simp only [digestCallOffset, digestDisplacement, BitVec.add_assoc] <;> rfl

private theorem digestBufferArgs (s : Cpu) (live : s.ms = none) :
    let t := digestBuffers s
    t.rip = s.rip + 6#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.regs.get .rdi = s.regs.get .rbx ∧ t.regs.get .rsi = s.regs.get .r12 := by
  simp (config := {decide := true}) [digestBuffers, finalCompressArgs, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView,
    Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem digestCountArgs (s : Cpu) (live : s.ms = none) :
    let t := shortCall s
    t.rip = s.rip + 11#64 ∧ t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [shortCall, shortArgs, storeCount, pointCount, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.writeMem, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Ea.addr, Ea.offset, BitVec.add_assoc]

structure FinalDigestInput (base : Val) (root stage : Cpu) (extra : Bool) : Prop where
  text : loaded final (base + 496#64) stage
  pc : stage.rip = base + 496#64 + BitVec.ofNat 64 (digestBufferOffset extra)
  live : stage.ms = none
  stack : stage.regs.get .rsp = root.regs.get .rsp - 328#64
  context : stage.regs.get .rbx = root.regs.get .rsp - 264#64
  buffer : stage.regs.get .r12 = root.regs.get .rsp - 192#64

structure FinalDigestDispatch (base : Val) (rights : Authority) (root stage : Cpu) (extra : Bool) : Prop where
  buffers : RepairedFinalAccess (base + 496#64) rights stage (finalCompressArgs.take 2)
  countArgs : RepairedFinalAccess (base + 496#64) rights (digestBuffers stage) shortArgs
  call : SeedCallPlacement final (base + 496#64) rights (digestArgs stage) (digestCallOffset extra) (digestDisplacement extra)
  geometry : FinalBlockPointers base root (digestCore extra stage)
  live : (digestCore extra stage).ms = none
  count : (digestCore extra stage).mem.readSize .q ((digestCore extra stage).regs.get .rdx) = 1#64
  preserved : ∀ r ∈ ([.rbx, .rbp, .r12] : List GPR), (digestCore extra stage).regs.get r = stage.regs.get r
  ret : (digestCore extra stage).mem.readSize .q ((digestCore extra stage).regs.get .rsp) =
    base + 496#64 + BitVec.ofNat 64 (digestCallOffset extra + 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryDigestDispatch {base : Val} {s stage : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    {extra : Bool} (caller : CallerEntry base s m extent auth) (input : FinalDigestInput base s stage extra) :
    FinalDigestDispatch base (logicalAuthority base s m extent) s stage extra := by
  let rights := logicalAuthority base s m extent
  let middle := digestBuffers stage
  let ready := digestArgs stage
  let core := digestCore extra stage
  have rules := codeAuthority caller final 496 (by decide +kernel)
  have buff := digestBufferArgs stage input.live
  have setup : RepairedFinalAccess (base + 496#64) rights stage (finalCompressArgs.take 2) :=
    fragmentPlacement_fromText (digestBufferChecked extra) input.pc input.text rules
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ buff.2.1
  have afterSetup := fragment_keepsOtherText setup rules input.text
  have prepare := digestCountArgs middle buff.2.1
  have counts := singleton_count_prepared middle buff.2.1
  have sp : middle.regs.get .rsp = s.regs.get .rsp - 328#64 := buff.2.2.2.1.trans input.stack
  have slot (k : Nat) (le : k ≤ 1032) (j : Nat) (fits : j < k) :
      canonical (s.regs.get .rsp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) = true ∧
        rights.writable (s.regs.get .rsp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    rw [callerFrameAddress s k le, BitVec.add_assoc, ← BitVec.ofNat_add]
    have wrote := caller_region_contains_offset _ caller.memory.frameValid (1032 - k + j)
      (by change 1032 - k + j < 1032; omega)
    exact ⟨caller.canonical _ (.inr (.inr wrote)), .inr wrote⟩
  have firstSP : ready.regs.get .rsp = s.regs.get .rsp - 328#64 := counts.2.2.1.trans sp
  have countStart : middle.rip = base + 496#64 + BitVec.ofNat 64 (digestBufferOffset extra + 6) := by
    rw [show middle.rip = _ from buff.1, input.pc, BitVec.add_assoc, BitVec.ofNat_add]
  have argumentData : observedDataGrants rights shortArgs middle := by
    have one : Crypto.BlsFpNeg.X86_64.localAccesses middle (storeCount (.imm 1)) =
        some [⟨true, middle.regs.get .rsp, 8⟩] := by
      simp [storeCount, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, BitVec.add_zero]
    refine ⟨⟨[⟨true, middle.regs.get .rsp, 8⟩], one, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a member p seen
    rw [List.mem_singleton] at member
    subst a
    obtain ⟨j, hj, eq⟩ := seen
    change j < 8 at hj
    subst p
    rw [sp]
    exact slot 328 (by decide) j (by omega)
  have arguments : RepairedFinalAccess (base + 496#64) rights middle shortArgs :=
    fragmentPlacement_fromText (digestCountChecked extra) countStart afterSetup rules argumentData counts.2.2.2
  have callAt : ready.rip = base + 496#64 + BitVec.ofNat 64 (digestCallOffset extra) := by
    rw [show ready.rip = _ from prepare.1, countStart, BitVec.add_assoc, ← show BitVec.ofNat 64 11 = 11#64 from rfl,
      ← BitVec.ofNat_add]
    cases extra <;> rfl
  have target : ready.rip + 5#64 + digestDisplacement extra = base + 784#64 := by rw [callAt]; exact digestTarget extra base
  have call : SeedCallPlacement final (base + 496#64) rights ready (digestCallOffset extra) (digestDisplacement extra) := by
    refine ⟨callAt, fragment_keepsOtherText arguments rules afterSetup, counts.2.2.2, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [callAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      have width : 168 ≤ Crypto.Keccak256.byteLength final := by decide +kernel
      have used : digestCallOffset extra ≤ 163 := by cases extra <;> decide
      exact rules.code _ (by omega)
    · intro a member p seen
      rw [seedCallAccess, List.mem_singleton] at member
      subst a
      obtain ⟨j, hj, eq⟩ := seen
      change j < 8 at hj
      subst p
      rw [firstSP, BitVec.sub_sub]
      exact slot 336 (by decide) j (by omega)
    · rw [target]
      exact caller.canonical _ (.inl (.inl (.inr (imageOffset caller 784 (by decide)))))
  have called := seedCall_replays final (base + 496#64) rights ready (digestCallOffset extra) (digestDisplacement extra)
    (by cases extra <;> decide) (digestCallChecked extra) call
  have args := call_operands ready (digestDisplacement extra) call.live call.canonical
  have count := preserves_countWord ready 1#64 (digestDisplacement extra)
    (counts.1.trans counts.2.2.1.symm) counts.2.1 call.live call.canonical
  have ret : core.mem.readSize .q (core.regs.get .rsp) =
      base + 496#64 + BitVec.ofNat 64 (digestCallOffset extra + 5) := by
    have read : core.mem.readSize .q (core.regs.get .rsp) = ready.rip + 5#64 := called.returnWord
    rw [read, callAt, BitVec.add_assoc, BitVec.ofNat_add]
  have preserve (r : GPR) (member : r ∈ ([.rbx, .rbp, .r12] : List GPR)) :
      core.regs.get r = stage.regs.get r := by
    have bufLive : middle.ms = none := buff.2.1
    have direct := Crypto.HMACSHA256.X86_64.direct_call ready (digestDisplacement extra) call.live call.canonical
    have first : core.regs.get r = ready.regs.get r := by
      change (step (seedCall (digestDisplacement extra)) ready).regs.get r = _
      rw [show step (seedCall (digestDisplacement extra)) ready = _ from direct]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
    have second : ready.regs.get r = middle.regs.get r := by
      change (run shortArgs middle).regs.get r = _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        simp (config := {decide := true}) [shortArgs, storeCount, pointCount, step, Cpu.stopped, bufLive,
          wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
          Cpu.writeMem, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Ea.addr, Ea.offset]
    have third : middle.regs.get r = stage.regs.get r := by
      have live := input.live
      change (run (finalCompressArgs.take 2) stage).regs.get r = _
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        simp (config := {decide := true}) [finalCompressArgs, step, Cpu.stopped, live, wellFormed2,
          Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg,
          Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same]
    exact first.trans (second.trans third)
  refine ⟨setup, arguments, call, ⟨called.pc.trans target, ?_,
    args.1.trans (prepare.2.1.trans (buff.2.2.2.2.1.trans input.context)),
    args.2.1.trans (prepare.2.2.trans (buff.2.2.2.2.2.trans input.buffer)),
    count.1.trans firstSP⟩, called.live, count.2, preserve, ret⟩
  rw [show core.regs.get .rsp = _ from called.stack, firstSP, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
theorem digestKeepsOther {base : Val} {root stage : Cpu} {rights : Authority} {extra : Bool}
    (placed : FinalDigestDispatch base rights root stage extra) (live : stage.ms = none)
    (stageSP : stage.regs.get .rsp = root.regs.get .rsp - 328#64) (p : Val)
    (awayCount : 8 ≤ (p - (root.regs.get .rsp - 328#64)).toNat)
    (awayLink : 8 ≤ (p - (root.regs.get .rsp - 336#64)).toNat) :
    (digestCore extra stage).mem.read p = stage.mem.read p := by
  let core := digestCore extra stage
  let middle := digestBuffers stage
  let ready := digestArgs stage
  have buffer := digestBufferArgs stage live
  have stack : middle.regs.get .rsp = root.regs.get .rsp - 328#64 := buffer.2.2.2.1.trans stageSP
  have middleLive : middle.ms = none := buffer.2.1
  have args : ready.mem = middle.mem.writeSize .q (middle.regs.get .rsp) 1#64 := by
    change (run shortArgs middle).mem = _
    simp (config := {decide := true}) [shortArgs, storeCount, pointCount, step, Cpu.stopped, middleLive, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.writeMem,
      Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Ea.addr, Ea.offset]
  have call := call_operands ready (digestDisplacement extra) placed.call.live placed.call.canonical
  have retSlot : ready.regs.get .rsp - 8#64 = root.regs.get .rsp - 336#64 :=
    call.2.2.2.2.1.symm.trans placed.geometry.stack
  have called : core.mem.read p = ready.mem.read p :=
    (congrArg (fun mem : Mem => mem.read p) call.2.2.2.2.2).trans
      (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ p (by rw [retSlot]; exact awayLink))
  have placedCount : ready.mem.read p = middle.mem.read p :=
    (congrArg (fun mem : Mem => mem.read p) args).trans
      (Crypto.HMACSHA256.X86_64.store64_outside _ _ _ p (by rw [stack]; exact awayCount))
  exact called.trans (placedCount.trans (congrArg (fun mem : Mem => mem.read p) buffer.2.2.1))

end Crypto.SHA512Blocks.X86_64.Caller
