import Proofs.AES128GHASH.X86.BlockPaths

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority move)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (copySteps copyByte copy_done copy_done_register)

def ReadWindow (a : Authority) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i)

def WriteWindow (a : Authority) (p : Val) (n : Nat) : Prop :=
  ∀ i < n, canonical (p + BitVec.ofNat 64 i) = true ∧ a.writable (p + BitVec.ofNat 64 i)

theorem read_span {a : Authority} {p : Val} {length off bytes : Nat}
    (within : off + bytes ≤ length) (access : ReadWindow a p length) :
    DataPermitted a ⟨false, p + BitVec.ofNat 64 off, bytes⟩ := by
  intro byte h
  obtain ⟨i, inside, address⟩ := h
  change i < bytes at inside
  rw [address]
  change canonical (p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = true ∧ _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access (off + i) (by omega)

theorem write_span {a : Authority} {p : Val} {length off bytes : Nat}
    (within : off + bytes ≤ length) (access : WriteWindow a p length) :
    DataPermitted a ⟨true, p + BitVec.ofNat 64 off, bytes⟩ := by
  intro byte h
  obtain ⟨i, inside, address⟩ := h
  change i < bytes at inside
  rw [address]
  change canonical (p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) = true ∧ _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access (off + i) (by omega)

def fullCycleCode : List Instr := (emptyGate ++ fullGate) ++ block_code

def fullProgram : Nat → List Instr
  | 0 => []
  | n + 1 => fullProgram n ++ fullCycleCode

theorem replay_full_cycle {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x2b#64) (code : CodeAuthority imageBytes base authority)
    (image : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (full : 16 ≤ (count s).toNat) (readable : ReadWindow authority (s.regs.get .rdx) 16) :
    ∃ events, Replay base authority s fullCycleCode events (runFullCycle s) := by
  have nonempty : count s ≠ 0#64 := by
    intro zero
    have value := congrArg BitVec.toNat zero
    change (count s).toNat = 0 at value
    omega
  obtain ⟨_, gate⟩ := replay_gates pc code image targets live df nonempty
  obtain ⟨guardPC, guard⟩ := guards_effect pc targets live nonempty
  let guarded := guards s
  have atBlock : guarded.rip = base + 0x5b#64 := by
    change (guards s).rip = _
    rw [guardPC, if_pos full]
  have useful : ReadWindow authority (guarded.regs.get .rdx) 16 := by
    have sameRegs : guarded.regs = s.regs := guard.regs
    rwa [sameRegs]
  have high : DataPermitted authority ⟨false, guarded.regs.get .rdx + 0#64, 8⟩ :=
    read_span (off := 0) (by decide) useful
  rw [BitVec.add_zero] at high
  have low : DataPermitted authority ⟨false, guarded.regs.get .rdx + 8#64, 8⟩ :=
    read_span (off := 8) (by decide) useful
  obtain ⟨_, block⟩ := replay_block atBlock code (gate.keeps_code code image) targets
    guard.live (guard.direction.trans df) high low
  exact ⟨_, gate.append block⟩

attribute [local irreducible] execute runBlock runFullBlocks runFullCycle

set_option maxRecDepth 8192 in
theorem replay_full_blocks {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x2b#64) (code : CodeAuthority imageBytes base authority)
    (image : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (n : Nat) (within : 16 * n ≤ (count s).toNat)
    (readable : ReadWindow authority (s.regs.get .rdx) (16 * n)) :
    ∃ events, Replay base authority s (fullProgram n) events (runFullBlocks s n) := by
  induction n with
  | zero => unfold fullProgram runFullBlocks; exact ⟨[], .nil _⟩
  | succ n ih =>
    let mid := runFullBlocks s n
    obtain ⟨_, prior⟩ := ih (by omega) (fun i fits => readable i (by omega))
    have progress : FullProgress s mid n := full_blocks_progress pc targets live n (by omega)
    have available : 16 ≤ (count mid).toNat := by rw [progress.remaining]; omega
    have nextReadable : ReadWindow authority (mid.regs.get .rdx) 16 := by
      intro i inside
      rw [progress.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readable _ (by omega)
    obtain ⟨_, next⟩ := replay_full_cycle (progress.pc.trans pc) code
      (prior.keeps_code code image) targets progress.live (progress.direction.trans df) available nextReadable
    unfold fullProgram runFullBlocks
    exact ⟨_, prior.append next⟩

private theorem setup_checked : checkFragment 0x3a setupTail = true := by decide +kernel
private theorem select_checked : checkFragment 0x53 selectTail = true := by decide +kernel

theorem setup_trace (s : Cpu) (live : s.ms = none) :
    dataTrace setupTail s = [⟨true, s.regs.get .rsp, 8⟩, ⟨true, s.regs.get .rsp + 8#64, 8⟩] := by
  let first := X86.step (zeroWord 0 8) s
  have firstRegister : first.regs.get .rsp = s.regs.get .rsp :=
    (congrArg (fun cpu : Cpu => cpu.regs.get .rsp) (zero_effect s 0 8 live)).trans rfl
  change [(⟨true, (fromReg .rsp 0).addr s (s.rip + 8#64), 8⟩ : DataAccess),
    ⟨true, (fromReg .rsp 8).addr first (first.rip + 9#64), 8⟩] = _
  simp [fromReg, Ea.addr, Ea.offset, firstRegister, ← BitVec.add_comm]

def tailCode (n : Nat) : List Instr :=
  (emptyGate ++ fullGate) ++ setupTail ++ List.replicate (n + 1) copyByte ++ selectTail ++ block_code

set_option maxRecDepth 8192 in
theorem replay_tail_cycle {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 0x2b#64) (code : CodeAuthority imageBytes base authority)
    (image : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (n : Nat) (length : count s = BitVec.ofNat 64 n) (nonzero : 0 < n) (short : n < 16)
    (apart : ∀ i < n, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (readable : ReadWindow authority (s.regs.get .rdx) n)
    (scratchR : ReadWindow authority (s.regs.get .rsp) 16)
    (scratchW : WriteWindow authority (s.regs.get .rsp) 16) :
    ∃ events, Replay base authority s (tailCode n) events (runTailCycle s n) := by
  let gated := guards s
  let cleared := execute setupTail gated
  let copied := copySteps cleared (n + 1)
  let ready := execute selectTail copied
  have size : (count s).toNat = n := by rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have nonempty : count s ≠ 0#64 := by
    intro empty
    have zero := congrArg BitVec.toNat empty
    change (count s).toNat = 0 at zero
    omega
  obtain ⟨_, gate⟩ := replay_gates pc code image targets live df nonempty
  obtain ⟨controlPC, control⟩ := guards_effect pc targets live nonempty
  have firstAt : gated.rip = base + 0x3a#64 := by
    change (guards s).rip = _
    rw [controlPC, size, if_neg (by omega)]
  have stack : gated.regs.get .rsp = s.regs.get .rsp := congrArg (fun r : Regs => r.get .rsp) control.regs
  have ptr : gated.regs.get .rdx = s.regs.get .rdx := congrArg (fun r : Regs => r.get .rdx) control.regs
  have padded : TailSetup gated cleared := setup_tail_effect gated control.live
  have setupGrant : DataGrants authority setupTail gated := by
    apply data_grants_of_trace setup_checked
    intro a present
    rw [setup_trace gated control.live] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    have high : DataPermitted authority ⟨true, s.regs.get .rsp + 0#64, 8⟩ :=
      write_span (off := 0) (by decide) scratchW
    rw [BitVec.add_zero] at high
    have low : DataPermitted authority ⟨true, s.regs.get .rsp + 8#64, 8⟩ :=
      write_span (off := 8) (by decide) scratchW
    rcases present with rfl | rfl
    · rw [stack]; exact high
    · rw [stack]; exact low
  obtain ⟨_, clear⟩ := replay_fragment setup_checked firstAt (gate.keeps_code code image)
    code setupGrant padded.live (control.direction.trans df)
  have copyAt : cleared.rip = base + 0x51#64 := by rw [padded.pc, firstAt, BitVec.add_assoc]; rfl
  have clearedSrc : cleared.regs.get .rsi = s.regs.get .rdx := padded.source.trans ptr
  have clearedDst : cleared.regs.get .rdi = s.regs.get .rsp := padded.dest.trans stack
  have clearedLen : cleared.regs.get .rcx = BitVec.ofNat 64 n :=
    (padded.regs .rcx (by decide) (by decide)).trans
      ((congrArg (fun r : Regs => r.get .rcx) control.regs).trans length)
  have clearedDF : cleared.flags.df = false := padded.df.trans (control.direction.trans df)
  have separated : ∀ i < n, n ≤ (cleared.regs.get .rsi + BitVec.ofNat 64 i - cleared.regs.get .rdi).toNat := by
    intro i fit
    rw [clearedSrc, clearedDst]
    exact Nat.le_trans (by omega) (apart i fit)
  have readCopy : ReadWindow authority (cleared.regs.get .rsi) n := by rwa [clearedSrc]
  have writeCopy : WriteWindow authority (cleared.regs.get .rdi) n := by
    intro i fit
    rw [clearedDst]
    exact scratchW i (by omega)
  obtain ⟨_, copies⟩ := replay_rep_movsb copyAt ((gate.append clear).keeps_code code image)
    code padded.live clearedDF n clearedLen (by omega) separated readCopy writeCopy
  obtain ⟨copiedPC, copiedLive, copiedFlags, _, _⟩ :=
    copy_done cleared n padded.live clearedDF clearedLen (by omega) separated
  have selectAt : copied.rip = base + 0x53#64 := by
    rw [show copied.rip = _ from copiedPC, copyAt, BitVec.add_assoc]
    rfl
  have chosen := select_tail_effect copied copiedLive
  have selectGrant : DataGrants authority selectTail copied :=
    data_grants_of_trace select_checked (fun a h => (List.not_mem_nil (show a ∈ [] from h)).elim)
  have dfCopied : copied.flags.df = false := (congrArg Flags.df copiedFlags).trans clearedDF
  obtain ⟨_, select⟩ := replay_fragment select_checked selectAt ((gate.append (clear.append copies)).keeps_code code image)
    code selectGrant chosen.live dfCopied
  have normal : ready.rip = base + 0x5b#64 := by rw [show ready.rip = _ from chosen.pc, selectAt, BitVec.add_assoc]; rfl
  have copiedSP : copied.regs.get .rsp = s.regs.get .rsp :=
    (copy_done_register cleared n padded.live clearedDF clearedLen (by omega) separated .rsp (by decide)
      (by decide) (by decide)).trans ((padded.regs .rsp (by decide) (by decide)).trans stack)
  have readySource : ready.regs.get .rdx = s.regs.get .rsp := chosen.source.trans copiedSP
  have readReady : ReadWindow authority (ready.regs.get .rdx) 16 := by rwa [readySource]
  have high : DataPermitted authority ⟨false, ready.regs.get .rdx + 0#64, 8⟩ :=
    read_span (off := 0) (by decide) readReady
  rw [BitVec.add_zero] at high
  obtain ⟨_, block⟩ := replay_block normal code ((gate.append (clear.append (copies.append select))).keeps_code code image)
    targets chosen.live (chosen.df.trans dfCopied) high (read_span (off := 8) (by decide) readReady)
  unfold tailCode runTailCycle padTail
  simp only [List.append_assoc]
  exact ⟨_, gate.append (clear.append (copies.append (select.append block)))⟩

#print axioms replay_full_blocks
#print axioms replay_tail_cycle
end AES128GHASH.X86_64
