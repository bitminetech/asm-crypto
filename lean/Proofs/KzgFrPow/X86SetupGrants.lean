import Proofs.KzgFrPow.X86Layout
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrInverse.X86_64 (copies literalCopyState literal_copy_effect literal_copy_cursors insertedLiteral copy_effect)
open Crypto.BlsG1Neg.X86_64 (copyWord copyWordState copy_word_effect copy_word_public copySequence)
open Crypto.X86_64 (Event)

theorem empty_step_grant (a : Authority) (s : Cpu) (i : Instr) (h : localAccesses s i = some []) :
    ∃ data, localAccesses s i = some data ∧ ∀ d ∈ data, DataPermitted a d :=
  ⟨[], h, by simp⟩

theorem Invocation.stack_grant {base : Val} (c : Invocation base) (write : Bool) (off width : Nat)
    (fit : off + width ≤ 200) :
    DataPermitted c.authority ⟨write, (totalStack c.cpu).base + BitVec.ofNat 64 off, width⟩ := by
  apply region_data c.authority _ c.stack_extent write _ off width fit
  cases write
  · exact c.stackRead
  · exact c.stackWrite

theorem frame_grants {base : Val} (c : Invocation base) (s : Cpu) (start : Nat)
    (fits : start + 48 ≤ 200) (live : s.ms = none)
    (stack : s.regs.get .rsp = (totalStack c.cpu).base + BitVec.ofNat 64 (start + 48))
    (locals : Val) :
    DataGrants c.authority
      ((saveSlots.map pushInstruction) ++ [⟨.bin .sub .q (.reg .rsp) (.imm locals), 4⟩]) s := by
  rw [data_grants_append]
  have atTop : s.regs.get .rsp = ((totalStack c.cpu).base + BitVec.ofNat 64 start) +
      BitVec.ofNat 64 (8 * saveSlots.length) := by
    rw [stack, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  refine ⟨push_grants saveSlots _ s live atTop ?_, ⟨empty_step_grant _ _ _ rfl, trivial⟩⟩
  intro offset inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.stack_grant true (start + offset) 8 (by change offset + 8 ≤ 48 at inside; omega)

theorem data_pair_grants {a : Authority} {s : Cpu} {op : Instr} {event : Crypto.ARM64.Imported.DataAccess}
    (observed : localAccesses s op = some [event]) (granted : DataPermitted a event) :
    ∃ events, localAccesses s op = some events ∧ ∀ d ∈ events, DataPermitted a d :=
  ⟨[event], observed, fun d hit => List.mem_singleton.mp hit ▸ granted⟩

theorem copy_grants {a : Authority} (count : Nat) (s : Cpu) (live : s.ms = none)
    (read : ∀ i < count, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < count, DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a (copySequence count) s := by
  induction count generalizing s with
  | zero => trivial
  | succ k ih =>
    rw [show copySequence (k + 1) = copyWord ++ copySequence k by simp [copySequence, List.replicate_succ],
      data_grants_append]
    have canRead := read 0 (by omega)
    have canWrite := write 0 (by omega)
    have h0 : BitVec.ofNat 64 (8 * 0) = 0#64 := rfl
    rw [h0, BitVec.add_zero] at canRead canWrite
    have stored : (step (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) s).regs.get .rdx = s.regs.get .rdx := by
      rw [Crypto.BlsG1Neg.X86_64.read_word _ live, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]
    have hRead :
        localAccesses s (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) =
          some [⟨false, s.regs.get .rcx, 8⟩] := by
      simp [Crypto.Poly1305.X86_64.loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
    have hWrite :
        localAccesses (step (Crypto.Poly1305.X86_64.loadWord .rax .rcx 0 3) s)
          (Crypto.Poly1305.X86_64.saveWord .rdx 0 .rax 3) = some [⟨true, s.regs.get .rdx, 8⟩] := by
      simp [Crypto.Poly1305.X86_64.saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
        Crypto.ChaCha20.X86_64.fromReg]
      exact stored
    refine ⟨⟨data_pair_grants hRead canRead, data_pair_grants hWrite canWrite,
      empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, trivial⟩, ?_⟩
    rw [copy_word_effect _ live]
    obtain ⟨src, dst, _, active, _⟩ := copy_word_public s
    apply ih _ (active.trans live)
    · intro i hi
      rw [src, BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i + 1)) by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm]]
      exact read (i + 1) (by omega)
    · intro i hi
      rw [dst, BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i + 1)) by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm]]
      exact write (i + 1) (by omega)

open Crypto.ARM64.Imported (DataAccess)

def OneAccess (s : Cpu) (offset : Val) (write : Bool) : DataAccess :=
  ⟨write, s.regs.get (if write then .rdx else .rcx) + offset, 8⟩

theorem one_load_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩ =
      some [OneAccess s off false] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_store_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩ =
      some [OneAccess s off true] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_load_public (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    let op : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
    (step op s).rip = s.rip + BitVec.ofNat 64 len ∧
      (step op s).regs.get .rdx = s.regs.get .rdx := by
  dsimp only
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]

theorem copy_one_word_grants {a : Authority} (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none)
    (read : DataPermitted a (OneAccess s off false)) (write : DataPermitted a (OneAccess s off true)) :
    DataGrants a (copyOneWord off len) s := by
  refine ⟨data_pair_grants (one_load_seen s off len) read, data_pair_grants (one_store_seen _ off len) ?_, trivial⟩
  unfold OneAccess
  change DataPermitted a ⟨true, (step _ s).regs.get .rdx + off, 8⟩
  rw [(one_load_public s off len live).2]
  exact write

set_option maxHeartbeats 900000 in
theorem copy_one_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (read : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) false))
    (write : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) true)) :
    DataGrants a copyOne s := by
  let t := literalCopyState s 0 3
  let u := literalCopyState t 8 4
  let v := literalCopyState u 16 4
  have preserve (z : Cpu) (off : Val) (len : Nat) (addr : Val) (write : Bool) :
      OneAccess (literalCopyState z off len) addr write = OneAccess z addr write := by
    obtain ⟨src, dst, _⟩ := literal_copy_cursors z off len
    cases write <;> simp only [OneAccess, Bool.false_eq_true, if_false, if_true, src, dst]
  rw [copyOne, data_grants_append, data_grants_append, data_grants_append]
  simp only [execute_append]
  have effect (state : Cpu) (off : Val) (len : Nat) (live : state.ms = none) :
      execute (copyOneWord off len) state = literalCopyState state off len := literal_copy_effect state off len live
  have second := effect (literalCopyState s 0 3) 8 4 live
  have third := effect (literalCopyState (literalCopyState s 0 3) 8 4) 16 4 live
  rw [effect s 0 3 live, second, third]
  have grant (state : Cpu) (off : Nat) (len : Nat) (fit : off + 8 ≤ 32) (alive : state.ms = none)
      (same : ∀ wr : Bool, OneAccess state (BitVec.ofNat 64 off) wr = OneAccess s (BitVec.ofNat 64 off) wr) :
      DataGrants a (copyOneWord (BitVec.ofNat 64 off) len) state :=
    copy_one_word_grants state _ len alive ((same false).symm ▸ read _ fit) ((same true).symm ▸ write _ fit)
  have recurrence (z : Cpu) (atPos : Val) (len off : Nat) (wr : Bool) :
      OneAccess (literalCopyState z atPos len) (BitVec.ofNat 64 off) wr = OneAccess z (BitVec.ofNat 64 off) wr :=
    preserve z atPos len _ wr
  exact ⟨⟨⟨grant s 0 3 (by decide) live (fun _ => rfl),
    grant t 8 4 (by decide) live (recurrence s 0 3 8)⟩,
    grant u 16 4 (by decide) live (fun wr => (recurrence t 8 4 16 wr).trans (recurrence s 0 3 16 wr))⟩,
    grant v 24 4 (by decide) live (fun wr => (recurrence u 16 4 24 wr).trans
      ((recurrence t 8 4 24 wr).trans (recurrence s 0 3 24 wr)))⟩


theorem scalar_grants {a : Authority} {code : List Instr} {s : Cpu}
    (known : code.all (fun op => !checkedSIMD op) = true) (grants : DataGrants a code s) :
    PowGrants a code s := by
  induction code generalizing s with
  | nil => trivial
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at known
    have parts := known
    have check : checkedSIMD op = false := parts.1
    exact ⟨by simpa only [powAccessed, check, if_false, Bool.false_eq_true] using grants.1, ih parts.2 grants.2⟩

theorem scalar_append {a : Authority} {pre tail : List Instr} {s t : Cpu}
    (run : execute pre s = t) (g₁ : DataGrants a pre s) (g₂ : DataGrants a tail t) :
    DataGrants a (pre ++ tail) s :=
  (data_grants_append _ _ _ _).mpr ⟨g₁, run.symm ▸ g₂⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem Invocation.setup_grants {base : Val} (c : Invocation base) : PowGrants c.authority powerSetup c.cpu := by
  let s := c.cpu
  have ptr := c.setup_pointers
  have push : DataGrants c.authority powerFrame s :=
    frame_grants c s 152 (by decide) c.live ptr.entrySP 104#64
  have f : execute powerFrame s = savedPowerFrame s := power_frame_effect s c.live
  have baseCursor : DataGrants c.authority copyInputCursors (savedPowerFrame s) :=
    ⟨empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, trivial⟩
  have readBase (i : Nat) (bounded : i < 4) :
      DataPermitted c.authority ⟨false, (baseCopyInput s).regs.get .rcx + BitVec.ofNat 64 (8*i), 8⟩ := by
    rw [ptr.src]
    exact region_data _ _ c.inputExtent false c.inputRead _ 8 (by change 8*i + 8 ≤ 32; omega)
  have writeBase (i : Nat) (bounded : i < 4) :
      DataPermitted c.authority ⟨true, (baseCopyInput s).regs.get .rdx + BitVec.ofNat 64 (8*i), 8⟩ := by
    rw [ptr.dst]
    exact region_data _ _ (c.slice_valid 80 32 (by decide)) true
      (fun p h => c.stackWrite p (c.inside_stack 80 32 (by decide) p h)) _ 8 (by change 8*i + 8 ≤ 32; omega)
  have copied : DataGrants c.authority copies (baseCopyInput s) := copy_grants 4 _ ptr.copiesLive readBase writeBase
  have oneCursor : DataGrants c.authority [locateOne, setAccumulator] (baseCopied s) :=
    ⟨empty_step_grant _ _ _ rfl, empty_step_grant _ _ _ rfl, trivial⟩
  have readOne (off : Nat) (fits : off + 8 ≤ 32) :
      DataPermitted c.authority (OneAccess (oneCopyInput s) (BitVec.ofNat 64 off) false) := by
    change DataPermitted c.authority ⟨false, (oneCopyInput s).regs.get .rcx + BitVec.ofNat 64 off, 8⟩
    rw [ptr.oneSrc]
    exact region_data _ _ c.oneExtent false c.oneRead _ 8 fits
  have writeOne (off : Nat) (fits : off + 8 ≤ 32) :
      DataPermitted c.authority (OneAccess (oneCopyInput s) (BitVec.ofNat 64 off) true) := by
    change DataPermitted c.authority ⟨true, (oneCopyInput s).regs.get .rdx + BitVec.ofNat 64 off, 8⟩
    rw [ptr.oneDst]
    exact region_data _ _ (c.slice_valid 48 32 (by decide)) true
      (fun p h => c.stackWrite p (c.inside_stack 48 32 (by decide) p h)) _ 8 fits
  have insertion : DataGrants c.authority copyOne (oneCopyInput s) :=
    copy_one_grants _ ptr.oneLive readOne writeOne
  have oneEffect : execute copyOne (oneCopyInput s) = oneCopied s :=
    Crypto.Kzg.FrInverse.X86_64.copies_one_effect _ ptr.oneLive
  have finish : DataGrants c.authority [setBitIndex] (oneCopied s) := ⟨empty_step_grant _ _ _ rfl, trivial⟩
  have f1 : execute (powerFrame ++ copyInputCursors) s = baseCopyInput s := by
    rw [execute_append, f]; rfl
  have f2 : execute ((powerFrame ++ copyInputCursors) ++ copies) s = baseCopied s := by
    rw [execute_append, f1]; rfl
  have f3 : execute (((powerFrame ++ copyInputCursors) ++ copies) ++ [locateOne, setAccumulator]) s = oneCopyInput s := by
    rw [execute_append, f2]; rfl
  have f4 : execute ((((powerFrame ++ copyInputCursors) ++ copies) ++ [locateOne, setAccumulator]) ++ copyOne) s = oneCopied s := by
    rw [execute_append, f3, oneEffect]
  have ready := scalar_append f4 (scalar_append f3 (scalar_append f2 (scalar_append f1 (scalar_append f push baseCursor) copied) oneCursor) insertion) finish
  exact scalar_grants (by decide +kernel) ready

end Crypto.Kzg.FrPow.X86_64
