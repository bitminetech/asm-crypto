import Proofs.ChaCha20.X86BlockReplay
import Proofs.X86_64.Interleaving

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (ReadsAgree MemoryEffect AccessForm)

private def overlay (s : Cpu) (m : Mem) : Cpu := {s with mem := m}

@[local simp] private theorem overlay_addr (s : Cpu) (m : Mem) (a : Ea) (pc : Val) :
    a.addr (overlay s m) pc = a.addr s pc := by
  rw [Ea.addr_eq_segBase_add, Ea.addr_eq_segBase_add]
  cases a.seg with
  | none => rfl
  | some seg => cases seg <;> rfl

@[local simp] private theorem overlay_rip (s : Cpu) (m : Mem) : (overlay s m).rip = s.rip := rfl
@[local simp] private theorem overlay_stopped (s : Cpu) (m : Mem) : (overlay s m).stopped = s.stopped := rfl
@[local simp] private theorem overlay_regs (s : Cpu) (m : Mem) : (overlay s m).regs = s.regs := rfl
@[local simp] private theorem overlay_xmm (s : Cpu) (m : Mem) (r : XmmReg) :
    (overlay s m).getXmm r = s.getXmm r := rfl
@[local simp] private theorem overlay_mem (s : Cpu) (m : Mem) : (overlay s m).mem = m := rfl
@[local simp] private theorem overlay_flags (s : Cpu) (m : Mem) : (overlay s m).flags = s.flags := rfl
@[local simp] private theorem overlay_status (s : Cpu) (m : Mem) : (overlay s m).ms = s.ms := rfl
@[local simp] private theorem overlay_context (s : Cpu) (m : Mem) : (overlay s m).mxcsr = s.mxcsr := rfl

theorem accessed_overlay (s : Cpu) (m : Mem) (i : Instr) : accessed i (overlay s m) = accessed i s := by
  unfold accessed
  cases accessForms i with
  | none => rfl
  | some forms =>
    simp only [Option.map_some, overlay_rip]
    apply congrArg some
    apply List.map_congr_left
    intro a ha
    simp only [AccessForm.eval, overlay_addr]

private theorem read_agree {s : Cpu} {m : Mem} {accesses : List DataAccess}
    (same : ReadsAgree accesses s.mem m) (sz : Size) (p : Val)
    (observed : ∀ j < sz.bytes, Crypto.X86_64.ObservedByte accesses false (p + BitVec.ofNat 64 j)) :
    (overlay s m).readMem sz p = s.readMem sz p :=
  Mem.readN_congr _ _ _ _ fun j hj => same _ (observed j hj)

private theorem load128 {s : Cpu} {m : Mem} {accesses : List DataAccess}
    (same : ReadsAgree accesses s.mem m) (p : Val)
    (observed : (⟨false, p, 16⟩ : DataAccess) ∈ accesses) :
    (overlay s m).readMem128 p = s.readMem128 p := by
  have low := read_agree same .q p (fun j hj => by
    refine ⟨_, observed, rfl, j, ?_, rfl⟩
    change j < 8 at hj
    change j < 16
    omega)
  have high := read_agree same .q (p + 8#64) (fun j hj => by
    refine ⟨_, observed, rfl, 8 + j, ?_, ?_⟩
    · change j < 8 at hj
      change 8 + j < 16
      omega
    · rw [BitVec.ofNat_add, BitVec.add_assoc])
  change ((((overlay s m).readMem .q (p + 8#64)).setWidth 128) <<< 64) |||
      (((overlay s m).readMem .q p).setWidth 128) =
    (((s.readMem .q (p + 8#64)).setWidth 128) <<< 64) ||| ((s.readMem .q p).setWidth 128)
  rw [low, high]

private theorem writes128 {scope : BorrowScope} (s : Cpu) (m : Mem)
    (same : KeepsBorrowed scope s.mem.read m.read) (p : Val) (v : BitVec 128) :
    KeepsBorrowed scope (s.writeMem128 p v).mem.read ((overlay s m).writeMem128 p v).mem.read := by
  have first := MemoryEffect.keeps (effect := .write .q p (v.setWidth 64)) same
  exact MemoryEffect.keeps (effect := .write .q (p + 8#64) ((v >>> 64).setWidth 64)) first

private theorem reads_scalar {s : Cpu} {m : Mem} {accesses : List DataAccess}
    (same : ReadsAgree accesses s.mem m) (sz : Size) (p : Val)
    (member : (⟨false, p, sz.bytes⟩ : DataAccess) ∈ accesses) :
    (overlay s m).readMem sz p = s.readMem sz p :=
  read_agree same sz p fun j hj => ⟨_, member, rfl, j, hj, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7600000 in
set_option linter.unusedSimpArgs false in
theorem block_step_locality {scope : BorrowScope} (i : Instr) (s : Cpu) (m : Mem) (accesses : List DataAccess)
    (known : blockForm i.op = true) (live : s.ms = none) (noLock : i.op.lockIllegal = false) (observed : accessed i s = some accesses)
    (borrowed : KeepsBorrowed scope s.mem.read m.read) (reads : ReadsAgree accesses s.mem m) :
    ∃ out, step i (overlay s m) = overlay (step i s) out ∧
      KeepsBorrowed scope (step i s).mem.read out.read := by
  rcases i with ⟨op, len⟩
  have form : BlockOp op := ((blockOp op).get known).down
  cases form
  case load r ea =>
    let addr := ea.addr s (s.rip + BitVec.ofNat 64 len)
    have view : accessed ⟨.vload .dqu r ea, len⟩ s = some [⟨false, addr, 16⟩] := rfl
    have read := load128 reads addr (by rw [view] at observed; rw [← Option.some.inj observed]; simp)
    refine ⟨m, ?_, ?_⟩
    · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, overlay_status, overlay_addr, overlay_rip, VMovKind.aligned, Bool.false_and]
      change ((overlay s m).setXmm r ((overlay s m).readMem128 addr)).setRip _ =
        overlay ((s.setXmm r (s.readMem128 addr)).setRip _) m
      rw [read]
      rfl
    · simpa only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, VMovKind.aligned, Bool.false_and, Cpu.setRip, Cpu.setXmm] using borrowed
  case store ea r =>
    let p := ea.addr s (s.rip + BitVec.ofNat 64 len)
    let v := s.getXmm r
    refine ⟨((overlay s m).writeMem128 p v).mem, ?_, ?_⟩
    · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, overlay_status, overlay_addr, overlay_rip, overlay_xmm, VMovKind.aligned, Bool.false_and]
      rfl
    · simpa only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, VMovKind.aligned, Bool.false_and, Cpu.setRip] using writes128 s m borrowed p v
  case loadWord sz r ea =>
    let p := ea.addr s (s.rip + BitVec.ofNat 64 len)
    have member : (⟨false, p, sz.bytes⟩ : DataAccess) ∈ accesses := by
      cases sz <;> simp only [accessed, accessForms, Crypto.X86_64.accessForms, Option.map_some,
        Option.map_none, reduceCtorEq, Option.some.injEq] at observed
      all_goals rw [← observed]
      all_goals exact List.mem_cons_self
    have read := reads_scalar reads sz p member
    refine ⟨m, ?_, ?_⟩
    · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, overlay_status, overlay_addr, overlay_rip]
      change ((overlay s m).setXmm r ((((overlay s m).readMem sz p).setWidth sz.bits).setWidth 128)).setRip _ =
        overlay ((s.setXmm r (((s.readMem sz p).setWidth sz.bits).setWidth 128)).setRip _) _
      rw [read]
      rfl
    · simpa only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
        noLock, Cpu.setRip, Cpu.setXmm] using borrowed
  case ret =>
    have member : (⟨false, s.regs.get .rsp, 8⟩ : DataAccess) ∈ accesses := by
      have view : accessed ⟨.ret, len⟩ s = some [⟨false, s.regs.get .rsp, 8⟩] := by
        simp [accessed, accessForms, Crypto.X86_64.accessForms, AccessForm.eval, Ea.addr, Ea.offset]
      rw [view] at observed
      rw [← Option.some.inj observed]
      exact List.mem_cons_self
    have read := reads_scalar reads .q _ member
    refine ⟨m, ?_, ?_⟩
    · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, overlay_status,
        noLock, overlay_regs, read]
      by_cases can : canonical (s.readMem .q (s.regs.get .rsp)) = true
      · rw [if_pos can, if_pos can]
        rfl
      · rw [if_neg can, if_neg can]
        simp [overlay, Cpu.halt, live]
    · simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, noLock]
      split <;> simpa only [Cpu.setReg, Cpu.halt, live] using borrowed
  all_goals
    refine ⟨m, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) [step, Cpu.stopped, live, Cpu.setRip, Cpu.setXmm, Cpu.halt, Cpu.setReg,
        Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRipChecked, vbinFlags, Cpu.withSimd, wellFormed2, Operand.isMem]
    all_goals repeat' split
    all_goals first | exact borrowed | rfl

end Crypto.ChaCha20.X86_64
