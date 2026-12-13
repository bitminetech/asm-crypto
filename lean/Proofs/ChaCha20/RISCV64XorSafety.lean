import Proofs.ChaCha20.RISCV64StreamGrants

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (FrameSlot HmacRoutine frameSlots saveOne loadOne enterCode returnCode
  reserveFrame enteredFrame_sp enteredFrame_pc)

def wrapperReserve (s : CPU) := s.reg 2#5 - 176#64

structure WrapperStackGrants (frame : Addr) (m : Arm64.Memory) : Prop where
  aligned : frame.toNat % 8 = 0
  readable : ∀ i < 13, m.canRead (atByte frame (64 + 8 * i)) 8 = true
  writable : ∀ i < 13, m.canWrite (atByte frame (64 + 8 * i)) 8 = true

private theorem index_bound : frameSlots.all (fun s => decide (s.index < 13)) = true := by decide +kernel

private theorem slot_align (p : Addr) (h : p.toNat % 8 = 0) (n : Nat) : (atByte p (64 + 8 * n)).toNat % 8 = 0 := by
  rw [atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem all_saves (s : CPU) (slots : List FrameSlot) :
    dataObservations (slots.map (fun slot => .core (saveOne .entry slot))) s =
      slots.map (fun slot => .write (atByte (s.reg 2#5) (64 + 8 * slot.index)) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    let op := Op.core (saveOne .entry slot)
    change .write (atByte (s.reg 2#5) (64 + 8 * slot.index)) .double ::
      dataObservations (tail.map (fun slot => .core (saveOne .entry slot))) (op.step s) = _
    rw [ih]
    rfl

private theorem restore_does_not_move_stack (s : CPU) (slot : FrameSlot) (h : slot.register ≠ 2#5) :
    ((Op.core (loadOne .entry slot)).step s).reg 2#5 = s.reg 2#5 := by
  apply Op.keeps_register
  exact fun r => h (Option.some.inj r)

private theorem all_loads (s : CPU) (slots : List FrameSlot) (safe : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataObservations (slots.map (fun slot => .core (loadOne .entry slot))) s =
      slots.map (fun slot => .read (atByte (s.reg 2#5) (64 + 8 * slot.index)) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    let op := Op.core (loadOne .entry slot)
    change .read (atByte (s.reg 2#5) (64 + 8 * slot.index)) .double ::
      dataObservations (tail.map (fun slot => .core (loadOne .entry slot))) (op.step s) = _
    rw [ih _ (fun j hj => safe j (List.mem_cons_of_mem _ hj)), restore_does_not_move_stack s slot (safe _ List.mem_cons_self)]
    rfl

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem exec_input_no_data (s : CPU) : dataObservations inputSetup s = [] := rfl

private theorem reserve_stack (s : CPU) : (reserveFrame .entry s).reg 2#5 = wrapperReserve s := by
  simp (config := { decide := true }) [reserveFrame, HmacRoutine.frameSize, wrapperReserve]

set_option maxRecDepth 8192 in
theorem enter_data (s : CPU) :
    dataObservations xorEnter s = frameSlots.map (fun slot =>
      .write (atByte (wrapperReserve s) (64 + 8 * slot.index)) .double) := by
  rw [xorEnter, data_observations_append _ inputSetup, exec_input_no_data, List.append_nil]
  let save : List Op := frameSlots.map (fun slot => .core (saveOne .entry slot))
  let reserve := Op.core (.scalar ⟨.addi 2#5 2#5 (-176#64), 2⟩)
  change dataObservations (reserve :: save) s = _
  have before : reserve.step s = reserveFrame .entry s := by
    simp only [reserve, reserveFrame, HmacRoutine.frameSize, Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg]
  change dataObservations save (reserve.step s) = _
  rw [before, all_saves, reserve_stack]

set_option maxRecDepth 8192 in
theorem return_data (s : CPU) :
    dataObservations xorReturn s = frameSlots.map (fun slot =>
      .read (atByte (s.reg 2#5) (64 + 8 * slot.index)) .double) := by
  have safe : frameSlots.all (fun slot => decide (slot.register ≠ 2#5)) = true := by decide +kernel
  let loads : List Op := frameSlots.map (fun slot => .core (loadOne .entry slot))
  let finish := [Op.core (.scalar ⟨.addi 2#5 2#5 176#64, 2⟩), Op.core (.scalar ⟨.ret, 2⟩)]
  have shape : xorReturn = xorSuccess :: (loads ++ finish) := rfl
  have empty (cpu : CPU) : dataObservations finish cpu = [] := rfl
  rw [shape]
  change dataObservations (loads ++ finish) (xorSuccess.step s) = _
  rw [xor_success_step, data_observations_append loads, empty, List.append_nil]
  simpa only [success_sp] using
    all_loads (successState s) _ (fun slot h => of_decide_eq_true (List.all_eq_true.mp safe slot h))

private theorem enters_granted (s : CPU) (m : Arm64.Memory) (grant : WrapperStackGrants (wrapperReserve s) m) :
    ∀ a ∈ dataObservations xorEnter s, a.permitted m = true := by
  rw [enter_data]
  intro a observed
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp observed
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (slot_align _ grant.aligned slot.index),
    grant.writable _ (of_decide_eq_true (List.all_eq_true.mp index_bound slot member))⟩

private theorem exits_granted (s : CPU) (m : Arm64.Memory) (grant : WrapperStackGrants (s.reg 2#5) m) :
    ∀ a ∈ dataObservations xorReturn s, a.permitted m = true := by
  rw [return_data]
  intro a observed
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp observed
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (slot_align _ grant.aligned slot.index),
    grant.readable _ (of_decide_eq_true (List.all_eq_true.mp index_bound slot member))⟩

theorem LinkedPath.executed {base : Addr} {s t : CPU} {ops : List Op}
    (path : LinkedPath base s ops t) : execute ops s = t := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

private theorem after_enter (s : CPU) : (streamSetup s).reg 2#5 = wrapperReserve s := by
  simp (config := { decide := true }) [streamSetup, setup_effect, enteredFrame_sp, wrapperReserve,
    HmacRoutine.frameSize, Crypto.HMACSHA256.RISCV64.setPC_reg]

attribute [local irreducible] execute runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem xor_data_granted {base : Addr} (s : CPU) (entry : XorEntry s)
    (slots : WrapperStackGrants (wrapperReserve s) s.mem) (grants : StreamGrants (streamSetup s) s.mem)
    (baseAligned : base.toNat % 2 = 0) (pc : s.pc = atByte base xorBodyOffset) (executable : s.mem.canExec base blockSize = true) :
    ∀ a ∈ dataObservations (xorPath s) s, a.permitted s.mem = true := by
  let start := streamSetup s
  let n := (remainingBytes start + 63) / 64
  let body := chunksPath n start
  let done := runChunks n start
  have ready : start.pc = atByte base (xorBodyOffset + 0x28) := by
    change (execute inputSetup (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s)).pc = _
    rw [setup_effect]
    change (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).pc + 12#64 = _
    rw [enteredFrame_pc, pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]
  have bodyDone : execute body start = done := (chunks_path baseAligned n start entry.stream rfl ready).executed
  have exitGrants : WrapperStackGrants (done.reg 2#5) s.mem := by
    rw [(stream_body n start rfl entry.stream).stack, after_enter]
    exact slots
  have entryCode : execute xorEnter s = start := enter_effect s
  have form : xorPath s = xorEnter ++ (body ++ xorReturn) := by rw [xorPath, List.append_assoc]
  rw [form, data_observations_append xorEnter, entryCode, data_observations_append body, bodyDone]
  intro a observed
  rcases List.mem_append.mp observed with first | later
  · exact enters_granted s s.mem slots a first
  · rcases List.mem_append.mp later with middle | last
    · exact chunks_data_granted n start s.mem entry.stream grants rfl ready baseAligned executable a middle
    · exact exits_granted done s.mem exitGrants a last

theorem xor_replay {base : Addr} (s : CPU) (entry : XorEntry s)
    (slots : WrapperStackGrants (wrapperReserve s) s.mem) (grants : StreamGrants (streamSetup s) s.mem)
    (baseAligned : base.toNat % 2 = 0) (pc : s.pc = atByte base xorBodyOffset)
    (image : loadedLinked base s) (block : s.mem.canExec base blockSize = true)
    (xor : s.mem.canExec (atByte base xorOffset) xorSize = true) :
    LinkedExecution base s (xorPath s) (observations (xorPath s) s) (runXor s) :=
  (xor_path s entry baseAligned pc).replay image baseAligned block xor
    (xor_data_granted s entry slots grants baseAligned pc block)

end Crypto.ChaCha20.RISCV64
