import Proofs.Ed25519Expand.X86PrefixAdmission
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

namespace Crypto.Ed25519.Expand.X86_64

open X86 Crypto.Ed25519.PublicKey.X86_64
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells read64_byte)
open Crypto.ARM64.Imported (read8_of_cell)

private def headerWord (i : Nat) : Val :=
  if i = 0 then 56#64 else if i = 1 then 24#64 else 32#64

set_option maxRecDepth 8192 in
private theorem header_memory (s : Cpu) (live : s.ms = none) :
    byteView (run expandDescriptorHeader s).mem = writeWords (byteView s.mem) (s.regs.get .rsp) headerWord 3 := by
  have effect :
      (run expandDescriptorHeader s).mem =
        ((s.mem.writeSize .q (s.regs.get .rsp) 56#64).writeSize .q (s.regs.get .rsp + 8#64) 24#64).writeSize
          .q (s.regs.get .rsp + 16#64) 32#64 := by
    simp (config := {decide := true}) [expandDescriptorHeader, atBase, step, Cpu.stopped, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.writeMem,
      Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne]
  rw [effect, byteView_write64, byteView_write64, byteView_write64]
  simp only [writeWords, headerWord]
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  rfl

private def payloadBase (s : Cpu) := s.regs.get .rsp + 24#64
private def payloadValue (s : Cpu) (i : Nat) := s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))
private def payloadCode (n : Nat) := (List.range n).flatMap expandWord

structure PayloadView (s out : Cpu) (n : Nat) : Prop where
  mem : byteView out.mem = writeWords (byteView s.mem) (payloadBase s) (payloadValue s) n
  stack : out.regs.get .rsp = s.regs.get .rsp
  source : out.regs.get .rdi = s.regs.get .rdi
  live : out.ms = none

private theorem expandWord_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    let out := run (expandWord i) s
    out.mem = s.mem.writeSize .q (payloadBase s + BitVec.ofNat 64 (8 * i)) (payloadValue s i) ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none := by
  simp (config := {decide := true}) [expandWord, atBase, payloadBase, payloadValue,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip,
    Cpu.setReg, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.ofNat_add]

set_option maxRecDepth 8192 in
theorem payload_effect (s : Cpu) (live : s.ms = none)
    (separate : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
      (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - payloadBase s).toNat)
    (n : Nat) (bound : n ≤ 4) : PayloadView s (run (payloadCode n) s) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, live⟩
  | succ n ih =>
    let old := run (payloadCode n) s
    have prior := ih (by omega)
    have step := expandWord_effect old n prior.live
    have layout : run (payloadCode (n + 1)) s = run (expandWord n) old := by
      simp only [payloadCode, List.range_succ, List.flatMap_append, List.flatMap_singleton, run, List.foldl_append]
      rfl
    rw [layout]
    refine ⟨?_, step.2.1.trans prior.stack, step.2.2.1.trans prior.source, step.2.2.2⟩
    have value : payloadValue old n = payloadValue s n := by
      unfold payloadValue
      rw [prior.source, byteView_read64, byteView_read64, prior.mem]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ n _ ((show 8 * n ≤ 32 by omega).trans (separate ⟨n, by omega⟩ j))
    have base : payloadBase old = payloadBase s := congrArg (· + 24#64) prior.stack
    rw [step.1, byteView_write64, prior.mem, value, base]
    rfl

structure ExpandDescriptorRead (s : Cpu) : Prop where
  live : s.ms = none
  away : ∀ i : Fin 32, 56 ≤
    (s.regs.get .rdi + BitVec.ofNat 64 i.val - (s.regs.get .rsp - 120#64)).toNat

private theorem delta (base a b : Val) : base + a - (base + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a = a + base := by ac_rfl
    _ = ((a - b) + b) + base := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (base + b) := by ac_rfl

private theorem readWord_bound (s : Cpu) (j : Fin 3) (k : Fin 8) :
    32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 k.val - payloadBase s).toNat := by
  unfold payloadBase
  rw [BitVec.add_assoc, delta]
  exact (show ∀ a : Fin 3, ∀ b : Fin 8, 32 ≤
    ((BitVec.ofNat 64 (8 * a.val) + BitVec.ofNat 64 b.val) - 24#64).toNat by decide +kernel) j k

private theorem payloadApart (s : Cpu) (data : ExpandDescriptorRead s) (i : Fin 4) (k : Fin 8) :
      32 ≤ ((expandHeader s).regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val - payloadBase (expandHeader s)).toNat := by
  have control := expandPrefix_control s data.live
  unfold payloadBase
  rw [control.headerSource, control.headerStack, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.sub_sub, BitVec.toNat_sub, show (24#64).toNat = 24 from rfl]
  have outside := data.away ⟨8 * i.val + k.val, by have := i.isLt; have := k.isLt; omega⟩
  change 56 ≤ (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val + k.val) - (s.regs.get .rsp - 120#64)).toNat at outside
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem expandPayload_headerWords (s : Cpu) (data : ExpandDescriptorRead s) (j : Fin 3) :
    (expandPayload s).mem.readSize .q ((s.regs.get .rsp - 120#64) + BitVec.ofNat 64 (8 * j.val)) =
      headerWord j.val := by
  let mid := expandHeader s
  have control := expandPrefix_control s data.live
  have payload : PayloadView mid (expandPayload s) 4 := payload_effect mid control.headerLive
    (payloadApart s data) 4 (by decide)
  have cells (k : Fin 8) : (byteView (expandPayload s).mem).cells
      (mid.regs.get .rsp + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 k.val) =
      (byteView mid.mem).cells (mid.regs.get .rsp + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 k.val) := by
    rw [payload.mem]
    exact writeWords_outside _ _ _ _ _ (readWord_bound mid j k)
  rw [← control.headerStack, byteView_read64]
  have headerView : byteView mid.mem = writeWords (byteView (expandSaved s).mem) ((expandSaved s).regs.get .rsp) headerWord 3 :=
    header_memory (expandSaved s) control.savedLive
  have sameStack : mid.regs.get .rsp = (expandSaved s).regs.get .rsp := control.headerStack.trans control.savedStack.symm
  exact (read64_eq_of_cells _ cells).trans (by
    rw [headerView, sameStack]
    exact writeWords_word _ _ _ 3 j.val j.isLt (by decide))

open Crypto.HMACSHA256.X86_64 (enteredFrame pushedMemory savedBase frame_saved_memory frame_saved_outside)

structure ExpandSeedSnapshot (s : Cpu) : Prop extends ExpandDescriptorRead s where
  outsideSaves : ∀ j : Fin 32, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - savedBase s).toNat

private theorem savedPushMemory (s : Cpu) (live : s.ms = none) : (expandSaved s).mem = pushedMemory s 6 := by
  have model : expandSaved s = Crypto.Poly1305.X86_64.enteredCaller s 72#64 4 :=
    Crypto.Poly1305.X86_64.caller_enter_execution s 72#64 4 live
  rw [model]
  exact (Crypto.Poly1305.X86_64.entered_caller_state s 72#64 4).2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem expandPayload_seedWord (s : Cpu) (ready : ExpandSeedSnapshot s) (i : Fin 4) :
    (expandPayload s).mem.readSize .q ((s.regs.get .rsp - 120#64) + 24#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
  let mid := expandHeader s
  have control := expandPrefix_control s ready.live
  have result : PayloadView mid (expandPayload s) 4 :=
    payload_effect mid control.headerLive (payloadApart s ready.toExpandDescriptorRead) 4 (by decide)
  have headerView : byteView mid.mem = writeWords (byteView (expandSaved s).mem) ((expandSaved s).regs.get .rsp) headerWord 3 :=
    header_memory (expandSaved s) control.savedLive
  have dst : payloadBase mid = s.regs.get .rsp - 120#64 + 24#64 :=
    congrArg (fun address : Val => address + 24#64) control.headerStack
  rw [byteView_read64, result.mem, ← dst, writeWords_word _ _ _ 4 i.val i.isLt (by decide),
    payloadValue, control.headerSource, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  let k : Fin 32 := ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have atSource : p = s.regs.get .rdi + BitVec.ofNat 64 k.val := by
    change s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val + j.val)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have before : (byteView mid.mem).cells p = (byteView (expandSaved s).mem).cells p := by
    rw [headerView]
    apply writeWords_outside
    rw [control.savedStack, atSource]
    exact (by decide : 24 ≤ 56).trans (ready.away k)
  have saved : (expandSaved s).mem.read p = s.mem.read p := by
    rw [savedPushMemory s ready.live, ← frame_saved_memory .entry s]
    apply frame_saved_outside
    rw [atSource]
    exact ready.outsideSaves k
  change (byteView mid.mem).cells p = (byteView s.mem).cells p
  exact before.trans (congrArg (fun value : BitVec 8 => some (none, value)) saved)

set_option maxRecDepth 8192 in
theorem expandPayload_keepsCallerCells (s : Cpu) (data : ExpandDescriptorRead s) (j : Fin 304) :
    (expandPayload s).mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val) := by
  let mid := expandHeader s
  let p := savedBase s + BitVec.ofNat 64 j.val
  have control := expandPrefix_control s data.live
  have payload : PayloadView mid (expandPayload s) 4 :=
    payload_effect mid control.headerLive (payloadApart s data) 4 (by decide)
  have headerView : byteView mid.mem =
      writeWords (byteView (expandSaved s).mem) ((expandSaved s).regs.get .rsp) headerWord 3 :=
    header_memory (expandSaved s) control.savedLive
  have placement : 32 ≤ (p - payloadBase mid).toNat := by
    change 32 ≤ (savedBase s + BitVec.ofNat 64 j.val - payloadBase mid).toNat
    rw [payloadBase, control.headerStack, savedBase]
    rw [BitVec.sub_eq_add_neg (s.regs.get .rsp) 48#64,
      BitVec.sub_eq_add_neg (s.regs.get .rsp) 120#64, BitVec.add_assoc, BitVec.add_assoc, delta]
    exact (show ∀ i : Fin 304, 32 ≤ ((-48#64 + BitVec.ofNat 64 i.val) - (-120#64 + 24#64)).toNat by decide +kernel) j
  have headerOutside : 24 ≤ (p - (expandSaved s).regs.get .rsp).toNat := by
    change 24 ≤ (savedBase s + BitVec.ofNat 64 j.val - (expandSaved s).regs.get .rsp).toNat
    rw [control.savedStack, savedBase, BitVec.sub_eq_add_neg (s.regs.get .rsp),
      BitVec.sub_eq_add_neg (s.regs.get .rsp), BitVec.add_assoc, delta]
    exact (show ∀ i : Fin 304, 24 ≤ ((-48#64 + BitVec.ofNat 64 i.val) - (-120#64)).toNat by decide +kernel) j
  have first : (byteView (expandPayload s).mem).cells p = (byteView mid.mem).cells p := by
    rw [payload.mem]
    exact writeWords_outside _ _ _ _ _ placement
  have second : (byteView mid.mem).cells p = (byteView (expandSaved s).mem).cells p := by
    rw [headerView]
    exact writeWords_outside _ _ _ _ _ headerOutside
  rw [← savedPushMemory s data.live, ← byteView_read, ← byteView_read]
  exact Crypto.ARM64.Imported.read8_of_cell p (first.trans second)

set_option maxRecDepth 8192 in
theorem expandPayload_seedBytes (s : Cpu) (ready : ExpandSeedSnapshot s) (i : Fin 32) :
    (expandPayload s).mem.read ((s.regs.get .rsp - 120#64) + 24#64 + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) := by
  let word : Fin 4 := ⟨i.val / 8, by have := i.isLt; omega⟩
  let byte : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have combined : 8 * word.val + byte.val = i.val := by dsimp [word, byte]; omega
  have data := expandPayload_seedWord s ready word
  rw [byteView_read64, byteView_read64] at data
  have sameByte := congrArg (fun w : Val => w.extractLsb' (8 * byte.val) 8) data
  dsimp only at sameByte
  rw [read64_byte _ _ byte, read64_byte _ _ byte, byteView_read, byteView_read] at sameByte
  rw [BitVec.add_assoc (s.regs.get .rsp - 120#64 + 24#64), BitVec.add_assoc (s.regs.get .rdi),
    ← BitVec.ofNat_add, combined] at sameByte
  exact sameByte

theorem expandPayload_keepsSavedFrame (s : Cpu) (data : ExpandDescriptorRead s) (j : Fin 56) :
    (expandPayload s).mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val) :=
  expandPayload_keepsCallerCells s data ⟨j.val, by have := j.isLt; omega⟩

end Crypto.Ed25519.Expand.X86_64
