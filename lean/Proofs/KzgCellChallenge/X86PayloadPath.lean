import Proofs.KzgCellChallenge.X86PayloadData
import Proofs.KzgCellChallenge.X86LocalRights

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.Challenge.X86_64 (move_q)

private def payloadRead (proof : Bool) : Instr :=
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rbp, disp := BitVec.ofNat 64 (payloadSlot proof)}), 4⟩

private theorem add_source (s : Cpu) (proof : Bool) (live : s.ms = none) :
    let t := step (payloadRead proof) s
    t.rip = s.rip + 4#64 ∧ t.ms = none ∧ t.mem = s.mem := by
  unfold payloadRead
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
  exact ⟨rfl, live, rfl⟩

theorem payload_load_rights {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (proof : Bool) (pc : s.rip = base + BitVec.ofNat 64 (if proof then 242 else 227))
    (live : s.ms = none) (req : s.regs.get .rbp = c.request.base) :
    Ready c.authority s [payloadRead proof, countLoad (BitVec.ofNat 64 (payloadStride proof))] := by
  have requestMem : c.request.request ∈ shared c.request (codeRegions image base c.cpu) := by
    simp [shared, RequestLayout.shared]
  have access : observes s (payloadRead proof) =
      some [⟨false, c.request.request.base + BitVec.ofNat 64 (payloadSlot proof), 8⟩] := by
    simp [observes, localAccesses, dataAccesses, operandAccess, payloadRead, Size.bytes,
      Ea.addr, Ea.offset, req, RequestLayout.request]
  have after := add_source s proof live
  have next : (step (payloadRead proof) s).rip = base + BitVec.ofNat 64 (if proof then 246 else 231) := by
    rw [after.1, pc, BitVec.add_assoc]
    cases proof <;> rfl
  refine ready_read_word c pc (by cases proof <;> decide) live requestMem (payloadSlot proof)
    (by cases proof <;> change _ ≤ 56 <;> decide) access ?_
  exact ready_none c next (by cases proof <;> decide) after.2.1 rfl trivial

theorem payload_ready {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    (proof : Bool) (pc : s.rip = base + (if proof then 238#64 else 216#64))
    (live : s.ms = none) (req : s.regs.get .rbp = c.request.base) :
    Ready c.authority s (if proof then prepareProof else preparePayload) := by
  cases proof
  · let add : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 16#64), 4⟩
    let mv : Instr := ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩
    let a := step add s
    let b := step mv a
    let d := step payloadShift b
    have h1 := add_imm_q s .rdi 16#64 live
    have aAlive : a.ms = none := congrArg Cpu.ms h1 |>.trans live
    have h2 := move_q a .rsi .r15 3 aAlive
    have bAlive : b.ms = none := congrArg Cpu.ms h2 |>.trans aAlive
    have h3 := step_shift_reg_nonzero (s := b) .shl .q .rsi 11 bAlive (by decide) (len := 4)
    have dAlive : d.ms = none := congrArg Cpu.ms h3 |>.trans bAlive
    have aPC : a.rip = base + 220#64 := by
      change (step ⟨.bin .add .q (.reg .rdi) (.imm 16#64), 4⟩ s).rip = _
      rw [h1, pc, BitVec.add_assoc]; rfl
    have bPC : b.rip = base + 223#64 := by
      change (step ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩ a).rip = _
      rw [h2, aPC, BitVec.add_assoc]; rfl
    have dPC : d.rip = base + 227#64 := by
      rw [show d.rip = b.rip + 4#64 from (word_linear b bAlive).2, bPC, BitVec.add_assoc]
      rfl
    have aReq : a.regs.get .rbp = c.request.base := by
      change (step ⟨.bin .add .q (.reg .rdi) (.imm 16#64), 4⟩ s).regs.get .rbp = _
      rw [h1]
      simpa [Regs.get_set_ne] using req
    have bReq : b.regs.get .rbp = c.request.base := by
      change (step ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩ a).regs.get .rbp = _
      rw [h2]
      simpa [Regs.get_set_ne] using aReq
    have dReq : d.regs.get .rbp = c.request.base := by
      change (step ⟨.shift .shl .q (.reg .rsi) (.imm8 11), 4⟩ b).regs.get .rbp = _
      rw [h3]
      simpa [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne] using bReq
    change Ready c.authority s [add, mv, payloadShift, payloadRead false, countLoad 2048#64]
    apply ready_none c (off := 216) pc (by decide) live rfl
    apply ready_none c (off := 220) aPC (by decide) aAlive rfl
    apply ready_none c (off := 223) bPC (by decide) bAlive rfl
    exact payload_load_rights c false dPC dAlive dReq
  · let op : Instr := ⟨.imulr .q .rsi (.reg .r15) (some 48#64), 4⟩
    let a := step op s
    have mulStep := step_imulr .q .rsi (.reg .r15) (some 48#64) live (by decide) (len := 4) rfl
    have aAlive : a.ms = none := congrArg Cpu.ms mulStep |>.trans live
    have next : a.rip = base + 242#64 := by
      change (step ⟨.imulr .q .rsi (.reg .r15) (some 48#64), 4⟩ s).rip = _
      rw [mulStep, pc, BitVec.add_assoc]
      rfl
    have aReq : a.regs.get .rbp = c.request.base := by
      change (step ⟨.imulr .q .rsi (.reg .r15) (some 48#64), 4⟩ s).regs.get .rbp = _
      rw [mulStep]
      simpa [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne] using req
    change Ready c.authority s [op, payloadRead true, countLoad 48#64]
    exact ready_none c (off := 238) pc (by decide) live rfl (payload_load_rights c true next aAlive aReq)

theorem exact_payload (image : Image) (proof : Bool) :
    checkSequence image (if proof then 238 else 216) (if proof then prepareProof else preparePayload) = true := by
  cases image <;> cases proof <;> decide +kernel

theorem payload_prepared {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (proof : Bool) (pc : s.rip = base + (if proof then 238#64 else 216#64))
    (live : s.ms = none) (req : s.regs.get .rbp = c.request.base) (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (payloadStart proof s) ∧
      events = eventsFor (if proof then prepareProof else preparePayload) s := by
  have atCode : s.rip = base + BitVec.ofNat 64 (if proof then 238 else 216) := by cases proof <;> exact pc
  obtain ⟨events, ran, _, shape⟩ :=
    replay_sequence (exact_payload image proof) atCode c.wrapper_authority code (payload_ready c proof pc live req)
  exact ⟨events, ran, shape⟩

theorem payload_register (s : Cpu) (live : s.ms = none) (proof : Bool) (r : GPR)
    (hdi : r ≠ .rdi) (hsi : r ≠ .rsi) (hcx : r ≠ .rcx) :
    (payloadStart proof s).regs.get r = s.regs.get r := by
  have notDI : GPR.rdi ≠ r := Ne.symm hdi
  have notSI : GPR.rsi ≠ r := Ne.symm hsi
  have notCX : GPR.rcx ≠ r := Ne.symm hcx
  cases proof
  · unfold payloadStart
    simp only [Bool.false_eq_true, if_false, preparePayload, run, List.foldl_cons, List.foldl_nil]
    rw [add_imm_q _ _ _ live, move_q _ _ _ _ (by exact live)]
    dsimp only
    rw [step_shift_reg_nonzero _ _ _ _ (by exact live) (by decide)]
    dsimp only
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ (by exact live) rfl]
    dsimp only
    rw [count_load _ _ (by exact live)]
    simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne, notDI, notSI, notCX]
  · unfold payloadStart
    simp only [if_pos rfl, if_true, prepareProof, run, List.foldl_cons, List.foldl_nil]
    rw [step_imulr _ _ _ _ live (by decide) rfl]
    dsimp only
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ (by exact live) rfl]
    dsimp only
    rw [count_load _ _ (by exact live)]
    simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Regs.get_set_ne, notSI, notCX]

end Crypto.Kzg.CellChallenge.X86_64
