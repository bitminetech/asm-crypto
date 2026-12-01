import Proofs.Poly1305.X86AeadKey

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left write64_cells_outside)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.X86_64 (Event byteView byteView_write64 byteView_read savedReg)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)

def initLabel : AeadMode → CallLabel
  | .seal => .sealInit
  | .openPacket => .openInit

def initArgsOffset : AeadMode → Nat
  | .seal => 0x51
  | .openPacket => 0x60

def aeadStatePtr (s : Cpu) : Word := aeadWorkspace s + 64#64

private theorem init_caller (mode : AeadMode) : (initLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem init_callee (mode : AeadMode) : (initLabel mode).callee = .initialize := by
  cases mode <;> rfl

theorem init_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (initArgsOffset mode) aeadInitArgs = true := by
  cases mode
  · exact fragments_checked.2.2.1
  · exact fragments_checked.2.2.2.1

private theorem init_args_no_data (a : Authority) (s : Cpu) : DataGrants a aeadInitArgs s := by
  apply data_grants_of_events (data := [])
  · rfl
  · simp

theorem AeadReplay.fragment {base mode} (call : AeadInvocation base mode) {s events}
    (prior : AeadReplay mode base call.authority call.cpu events s)
    {off : Nat} {ops : List Instr}
    (checked : checkFragment (routineInstructions (aeadRoutine mode)) off ops = true)
    (pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 off)
    (grants : DataGrants call.authority ops s) (running : (execute ops s).ms = none) :
    ∃ observed, AeadReplay mode base call.authority call.cpu (events ++ observed) (execute ops s) ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        call.authority s ops observed (execute ops s) := by
  have hot : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have code := call.codeGrants _ hot
  obtain ⟨observed, tail⟩ := fragment_replay checked pc (prior.keeps_code code (call.code _ hot)) code grants running
  exact ⟨observed, prior.append (.poly (tail.linked hot)), tail⟩

structure AeadInitialized {base mode} (call : AeadInvocation base mode) (out : Cpu) (before : Arm64.Memory) : Prop where
  pc : out.rip = resume base (initLabel mode)
  stack : out.regs.get .rsp = aeadWorkspace call.cpu
  live : out.ms = none
  state : byteView out.mem = initStateMemory before (aeadStatePtr call.cpu) (readKeyWords before (aeadWorkspace call.cpu))
  derived : readBytes before (aeadWorkspace call.cpu) 64 = Crypto.Reference.chacha20Block call.key 0 call.nonce

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
theorem aead_initialize_poly1305 {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) (state : AeadBlockState call s) :
    ∃ out events before, AeadReplay mode base call.authority call.cpu events out ∧ AeadInitialized call out before ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ p, 264 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.read p = s.mem.read p) ∧
      ∃ argTrace init, events = first ++ argTrace ++ init ∧
        FragmentTrace aeadInitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode)) [] argTrace ∧
        LeafCallTrace initImage base (initLabel mode) .initialize (aeadWorkspace call.cpu) (aeadWorkspace call.cpu)
          (aeadStatePtr call.cpu) init := by
  let label := initLabel mode
  let ready := execute aeadInitArgs s
  let inside := enteredCall base label ready
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := init_caller mode ▸ active
  have init : CallRoutine.initialize ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := init_callee mode ▸ init
  have startPC : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode) := by
    rw [state.pc]
    cases mode <;> simp only [resume, callPC, keyLabel, encoding, CallLabel.caller, aeadRoutine, initArgsOffset, BitVec.add_assoc] <;> rfl
  obtain ⟨pc, memory, live, regs⟩ := aead_init_args_effect s state.live
  obtain ⟨middle, front, argReplay⟩ := prior.fragment call (init_fragment mode) startPC (init_args_no_data _ s) live
  have codePC : ready.rip = callPC base label := by
    change ready.rip = _ at pc
    rw [pc, startPC, BitVec.add_assoc]
    cases mode <;> rfl
  have sp : ready.regs.get .rsp = aeadWorkspace call.cpu := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ .rsp)]
    exact state.stack
  have site := front.callReady call rfl label caller callee codePC live sp
  have dst : inside.regs.get .rdi = aeadStatePtr call.cpu := by
    rw [enteredCall_reg _ _ _ _ (by decide), regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi),
      Regs.get_set_same, state.stack]
    rfl
  have source : inside.regs.get .rsi = aeadWorkspace call.cpu := by
    rw [enteredCall_reg _ _ _ _ (by decide), regs, Regs.get_set_same]
    exact state.stack
  have link : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
    rw [show inside.regs.get .rsp = ready.regs.get .rsp - 8#64 by simp [inside, enteredCall],
      sp, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have entry : InitEntry inside := by
    refine ⟨live, ?_, ?_, ?_⟩
    · rw [enteredCall_return]
      exact site.canonicalResume
    · intro i j a b hi hj collision
      rw [source, dst, aeadStatePtr] at collision
      simp only [BitVec.add_assoc] at collision
      have offsets := congrArg (fun p => p - (aeadWorkspace call.cpu + 0#64)) collision
      change (_ + _) - (_ + _) = (_ + _) - (_ + _) at offsets
      simp only [bv_add_sub_add_left, BitVec.sub_zero] at offsets
      have low : 8 * i + a.val < 32 := by have := a.isLt; omega
      have high : 8 * j + b.val < 64 := by have := b.isLt; omega
      have words := congrArg BitVec.toNat offsets
      simp only [BitVec.add_assoc, bv_add_sub_add_left, BitVec.sub_zero, ← BitVec.ofNat_add, BitVec.toNat_ofNat] at words
      change (8 * i + a.val) % 2 ^ 64 = (64 + (8 * j + b.val)) % 2 ^ 64 at words
      omega
    · intro i
      rw [link, dst, aeadStatePtr, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      have := i.isLt
      omega
  have grants : InitGrants (routineAddress base .initialize) call.authority inside := by
    refine ⟨(call.codeGrants .initialize init).code, ?_, ?_, ?_⟩
    · intro i hi
      change Readable call.authority (inside.regs.get .rsi + BitVec.ofNat 64 i)
      change i < 32 at hi
      rw [source, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (136 + i) (by omega)
    · intro i hi
      change Writable call.authority (inside.regs.get .rdi + BitVec.ofNat 64 i)
      change i < 64 at hi
      have addr : inside.regs.get .rdi = (aeadStack call.cpu).base + 200#64 := by
        rw [dst, aeadStatePtr, aead_workspace, BitVec.add_assoc]
        rfl
      rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (200 + i) (by omega)
    · intro i hi
      rw [linkPtr, link, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (128 + i) (by omega)
  obtain ⟨tail, result, mapped, body⟩ := init_call label ready site (init_callee mode) caller init entry grants
  rw [dst, source] at mapped
  have held : readBytes (byteView inside.mem) (aeadWorkspace call.cpu) 64 =
      readBytes (byteView s.mem) (aeadWorkspace call.cpu) 64 := by
    apply Vector.ext
    intro i hi
    have m : (byteView inside.mem).cells (aeadWorkspace call.cpu + BitVec.ofNat 64 i) =
        (byteView s.mem).cells (aeadWorkspace call.cpu + BitVec.ofNat 64 i) := by
      change (byteView (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (resume base label))).cells _ = _
      rw [byteView_write64, memory, sp, write64_cells_outside]
      rw [BitVec.sub_eq_add_neg (aeadWorkspace call.cpu), bv_add_sub_add_left]
      rw [BitVec.sub_eq_add_neg]
      change (8 : Nat) ≤ (BitVec.ofNat 64 i + 8#64).toNat
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, m]
  have unchanged (i : Fin 6) : ready.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have ok : ∀ j : Fin 6, GPR.rsi ≠ savedReg j ∧ GPR.rdi ≠ savedReg j := by decide +kernel
    rw [regs, Regs.get_set_ne _ _ _ _ (ok i).1, Regs.get_set_ne _ _ _ _ (ok i).2]
  have other : ∀ p, 264 ≤ (p - (aeadStack call.cpu).base).toNat →
      (execute initProgram inside).mem.read p = s.mem.read p := by
    intro p off
    have st : aeadStatePtr call.cpu = (aeadStack call.cpu).base + 200#64 := by
      rw [aeadStatePtr, aead_workspace, BitVec.add_assoc]
      rfl
    have outside : 64 ≤ (p - aeadStatePtr call.cpu).toNat := by
      rw [st, copy_offset_distance _ _ 200 (by omega)]
      omega
    have unchanged := initStateMemory_frame (byteView inside.mem) (aeadStatePtr call.cpu)
      (readKeyWords (byteView inside.mem) (aeadWorkspace call.cpu)) p outside
    have changed := congrArg (fun m : Arm64.Memory => m.cells p) mapped
    simp only at changed
    have saved : (byteView inside.mem).cells p = (byteView s.mem).cells p := by
      change (byteView (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (resume base label))).cells p = _
      rw [byteView_write64, memory, write64_cells_outside]
      change 8 ≤ (p - inside.regs.get .rsp).toNat
      rw [link, copy_offset_distance _ _ 128 (by omega)]
      omega
    exact Crypto.ARM64.Imported.read8_of_cell p ((changed.trans unchanged).trans saved)
  have atStack : linkPtr inside = aeadWorkspace call.cpu - 8#64 := by
    rw [linkPtr, show inside = enteredCall base label ready from rfl, enteredCall, Regs.get_set_same, sp]
  have head : tail = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ tail.tail := by
    rw (occs := .pos [1]) [result.observation]
    show callTrace label ready ++ tail.tail = _
    rw [callTrace, callerObservation, codePC, sp]
    rfl
  exact ⟨_, _, byteView inside.mem, front.append (.poly result.replay),
    ⟨result.returns, result.stack.trans sp, result.running, mapped, held.trans state.derived⟩,
    fun i => (result.saved i).trans (unchanged i), other,
    ⟨middle, tail, rfl, FragmentTrace.of_replay argReplay startPC live rfl,
      ⟨call.authority, inside, execute initProgram inside, body, head,
        by simp only [inside, enteredCall, init_callee mode, label], source, dst, atStack⟩⟩⟩

end Crypto.Poly1305.X86_64
