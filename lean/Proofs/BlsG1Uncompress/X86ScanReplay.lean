import Proofs.BlsG1Uncompress.X86ReplayBridge
import Proofs.BlsG1Neg.X86CopyTrace
import Proofs.BlsG1Uncompress.X86ProfileWrapper

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

def scanPrefix : List Instr := tailScan.take 1
def scanSuffix : List Instr := tailScan.drop 2

theorem scan_partition : tailScan = scanPrefix ++ [scanHalfword] ++ scanSuffix := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scan_prefix_checked : checkFragment 0x42 scanPrefix = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scan_suffix_checked : checkFragment 0x4a scanSuffix = true := by decide +kernel

theorem scan_linked {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights)
    (prefixGrants : DataGrants rights scanPrefix s)
    (prefixLive : (execute scanPrefix s).ms = none)
    (halfPc : (execute scanPrefix s).rip = base + 0x46#64)
    (halfImage : loaded x86Instructions base (execute scanPrefix s))
    (halfGrants : PermittedAccesses rights (execute scanPrefix s) scanHalfword
      [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])
    (suffixPc : (step scanHalfword (execute scanPrefix s)).rip = base + 0x4a#64)
    (suffixImage : loaded x86Instructions base (step scanHalfword (execute scanPrefix s)))
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s)))
    (suffixLive : (execute scanSuffix (step scanHalfword (execute scanPrefix s))).ms = none) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  obtain ⟨preEvents, preRun⟩ := wrapper_replay scan_prefix_checked pc image entry prefixGrants prefixLive
  have middle := halfword_linked (execute scanPrefix s) halfPc halfImage prefixLive halfGrants
  obtain ⟨postEvents, postRun⟩ := wrapper_replay scan_suffix_checked suffixPc suffixImage entry suffixGrants suffixLive
  refine ⟨preEvents ++ [( (execute scanPrefix s).rip, scanHalfword,
    [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])] ++ postEvents, ?_, ?_⟩
  · rw [scan_partition, Crypto.Poly1305.X86_64.execute_append]
    rw [Crypto.Poly1305.X86_64.execute_append]
    simpa only [execute, List.foldl_cons, List.foldl_nil, List.append_assoc] using
      (replay_linked preRun).append (middle.append (replay_linked postRun))
  · rw [Crypto.BlsG1Neg.X86_64.replay_observes preRun, Crypto.BlsG1Neg.X86_64.replay_observes postRun]
    rw [scan_partition, Crypto.BlsG1Neg.X86_64.observations_append,
      Crypto.BlsG1Neg.X86_64.observations_append]
    simp [Crypto.BlsG1Neg.X86_64.observations, halfword_observation,
      execute, List.append_assoc]

private theorem prefix_shape : scanPrefix =
    [⟨.movx .zero .d .b .rax (.mem (Crypto.ChaCha20.X86_64.fromReg .rbx 1)), 4⟩] := by
  decide +kernel

private theorem prefix_effect (s : Cpu) (live : s.ms = none) :
    let t := execute scanPrefix s
    t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  rw [prefix_shape]
  change (step _ s).rip = _ ∧ (step _ s).mem = _ ∧ (step _ s).ms = none
  rw [step_movx_memsrc .zero .d .b .rax _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, live]

theorem scan_linked_of_entry {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (prefixGrants : DataGrants rights scanPrefix s)
    (halfGrants : PermittedAccesses rights (execute scanPrefix s) scanHalfword
      [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s))) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  have prefixFacts := prefix_effect s live
  change first.rip = _ ∧ first.mem = s.mem ∧ first.ms = none at prefixFacts
  have halfPc : first.rip = base + 0x46#64 := by rw [prefixFacts.1, pc, BitVec.add_assoc]; rfl
  have halfImage : loaded x86Instructions base first := by
    intro i bound
    change UInt8.ofBitVec (first.mem.read _) = _
    rw [prefixFacts.2.1]
    exact image i bound
  have halfEffect := halfword_effect first prefixFacts.2.2
  have suffixPc : (step scanHalfword first).rip = base + 0x4a#64 := by
    rw [halfEffect, halfPc, BitVec.add_assoc]; rfl
  have suffixImage : loaded x86Instructions base (step scanHalfword first) := by
    rw [halfEffect]
    exact halfImage
  have suffixLive : (execute scanSuffix (step scanHalfword first)).ms = none := by
    have result := (scan_tail s live).live
    rw [scan_partition, Crypto.Poly1305.X86_64.execute_append,
      Crypto.Poly1305.X86_64.execute_append] at result
    exact result
  exact scan_linked s pc image entry prefixGrants prefixFacts.2.2 halfPc halfImage halfGrants
    suffixPc suffixImage suffixGrants suffixLive

theorem halfword_grants {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x46#64) (entry : CodeAuthority x86Instructions base rights)
    (input : ∀ j < 2, canonical (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 j)) :
    PermittedAccesses rights s scanHalfword [⟨false, s.regs.get .rbx + 2#64, 2⟩] := by
  constructor
  · intro p hit
    obtain ⟨j, bound, rfl⟩ := hit
    change j < 4 at bound
    have limit : 0x46 + j < Crypto.Keccak256.byteLength x86Instructions := by
      have total : 0x4a ≤ Crypto.Keccak256.byteLength x86Instructions := by decide +kernel
      omega
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code (0x46 + j) limit
  · intro access member p hit
    have same : access = ⟨false, s.regs.get .rbx + 2#64, 2⟩ := List.mem_singleton.mp member
    subst access
    obtain ⟨j, bound, rfl⟩ := hit
    exact input j bound

theorem scan_prefix_grants (s : Cpu) (rights : Authority)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j)) :
    DataGrants rights scanPrefix s := by
  rw [prefix_shape]
  refine ⟨⟨[⟨false, s.regs.get .rbx + 1#64, 1⟩], ?_, ?_⟩, trivial⟩
  · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
  · intro access member p hit
    have same : access = ⟨false, s.regs.get .rbx + 1#64, 1⟩ := List.mem_singleton.mp member
    subst access
    obtain ⟨j, bound, rfl⟩ := hit
    have : j = 0 := by change j < 1 at bound; omega
    subst j
    simpa using input 1 (by decide)

private theorem prefix_input (s : Cpu) (live : s.ms = none) :
    (execute scanPrefix s).regs.get .rbx = s.regs.get .rbx := by
  rw [prefix_shape]
  change (step _ s).regs.get .rbx = _
  rw [step_movx_memsrc .zero .d .b .rax _ live rfl]
  simp (config := {decide := true}) [Cpu.setReg, Cpu.setRip, Regs.get_set_ne]

theorem scan_linked_with_input {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j))
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s))) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  have firstPc : first.rip = base + 0x46#64 := by
    have pos := (prefix_effect s live).1
    rw [pos, pc, BitVec.add_assoc]
    rfl
  have firstInput : first.regs.get .rbx = s.regs.get .rbx := prefix_input s live
  have halfRead (j : Nat) (bound : j < 2) :
      canonical (first.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (first.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) := by
    rw [firstInput, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact input (2 + j) (by omega)
  exact scan_linked_of_entry s pc image entry live (scan_prefix_grants s rights input)
    (halfword_grants first firstPc entry halfRead) suffixGrants

private def scanOrReg : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
private def scanLoadFour : Instr :=
  ⟨.mov .d (.reg .rcx) (.mem (Crypto.ChaCha20.X86_64.fromReg .rbx 4)), 3⟩
private def scanOrAt (offset : Nat) : Instr :=
  ⟨.bin .or .q (.reg .rax) (.mem (Crypto.ChaCha20.X86_64.fromReg .rbx (BitVec.ofNat 64 offset))), 4⟩

private theorem suffix_shape : scanSuffix =
    [scanOrReg, scanLoadFour, scanOrReg, scanOrAt 8, scanOrAt 16,
      scanOrAt 24, scanOrAt 32, scanOrAt 40] := by decide +kernel


private theorem or_register_preserves (s : Cpu) (live : s.ms = none) :
    (step scanOrReg s).regs.get .rbx = s.regs.get .rbx ∧ (step scanOrReg s).ms = none := by
  rw [scanOrReg, step_or_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get_set_ne, live]

private theorem load_four_preserves (s : Cpu) (live : s.ms = none) :
    (step scanLoadFour s).regs.get .rbx = s.regs.get .rbx ∧ (step scanLoadFour s).ms = none := by
  rw [scanLoadFour, step_mov_reg_mem .d .rcx _ live rfl]
  simp (config := {decide := true}) [Cpu.setReg, Cpu.setRip, Regs.get_set_ne, live]

private theorem or_at_preserves (s : Cpu) (offset : Nat) (live : s.ms = none) :
    (step (scanOrAt offset) s).regs.get .rbx = s.regs.get .rbx ∧ (step (scanOrAt offset) s).ms = none := by
  rw [scanOrAt, step_or_reg_op .q .rax false _ live rfl]
  simp (config := {decide := true}) [Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get_set_ne, live]

private def ReadInput (rights : Authority) (s : Cpu) : Prop :=
  ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j)

private def SafeInput (rights : Authority) (s : Cpu) : Prop := s.ms = none ∧ ReadInput rights s

private theorem safe_after (rights : Authority) (s t : Cpu) (safe : SafeInput rights s)
    (stable : t.regs.get .rbx = s.regs.get .rbx ∧ t.ms = none) : SafeInput rights t := by
  refine ⟨stable.2, ?_⟩
  intro j bound
  rw [stable.1]
  exact safe.2 j bound

private theorem read_span (s : Cpu) (rights : Authority) (readable : ReadInput rights s)
    (offset width : Nat) (fits : offset + width ≤ 48) (p : Val)
    (hit : Crypto.X86_64.DataByte ⟨false, s.regs.get .rbx + BitVec.ofNat 64 offset, width⟩ p) :
    canonical p = true ∧ rights.readable p := by
  obtain ⟨j, bound, rfl⟩ := hit
  change j < width at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact readable (offset + j) (by omega)

private def InstrGrants (rights : Authority) (s : Cpu) (i : Instr) : Prop :=
  ∃ data, Crypto.BlsFpNeg.X86_64.localAccesses s i = some data ∧
    ∀ a ∈ data, ∀ p, Crypto.X86_64.DataByte a p → canonical p = true ∧
      (if a.write then rights.writable p else rights.readable p)

private theorem or_register_grant (rights : Authority) (s : Cpu) : InstrGrants rights s scanOrReg := by
  refine ⟨[], ?_, by simp⟩
  rfl

private theorem load_four_grant (rights : Authority) (s : Cpu) (safe : SafeInput rights s) :
    InstrGrants rights s scanLoadFour := by
  refine ⟨[⟨false, s.regs.get .rbx + 4#64, 4⟩], ?_, ?_⟩
  · simp [scanLoadFour, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
  · intro a member p hit
    have same : a = ⟨false, s.regs.get .rbx + 4#64, 4⟩ := List.mem_singleton.mp member
    subst a
    exact read_span s rights safe.2 4 4 (by decide) p hit

private theorem or_at_grant (rights : Authority) (s : Cpu) (safe : SafeInput rights s)
    (offset : Nat) (fits : offset + 8 ≤ 48) : InstrGrants rights s (scanOrAt offset) := by
  refine ⟨[⟨false, s.regs.get .rbx + BitVec.ofNat 64 offset, 8⟩], ?_, ?_⟩
  · simp [scanOrAt, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]
  · intro a member p hit
    have same : a = ⟨false, s.regs.get .rbx + BitVec.ofNat 64 offset, 8⟩ := List.mem_singleton.mp member
    subst a
    exact read_span s rights safe.2 offset 8 fits p hit

private theorem scan_suffix_grants (rights : Authority) (s : Cpu) (safe : SafeInput rights s) :
    DataGrants rights scanSuffix s := by
  let s1 := step scanOrReg s
  let s2 := step scanLoadFour s1
  let s3 := step scanOrReg s2
  let s4 := step (scanOrAt 8) s3
  let s5 := step (scanOrAt 16) s4
  let s6 := step (scanOrAt 24) s5
  let s7 := step (scanOrAt 32) s6
  have h1 : SafeInput rights s1 := safe_after rights s s1 safe (or_register_preserves s safe.1)
  have h2 : SafeInput rights s2 := safe_after rights s1 s2 h1 (load_four_preserves s1 h1.1)
  have h3 : SafeInput rights s3 := safe_after rights s2 s3 h2 (or_register_preserves s2 h2.1)
  have h4 : SafeInput rights s4 := safe_after rights s3 s4 h3 (or_at_preserves s3 8 h3.1)
  have h5 : SafeInput rights s5 := safe_after rights s4 s5 h4 (or_at_preserves s4 16 h4.1)
  have h6 : SafeInput rights s6 := safe_after rights s5 s6 h5 (or_at_preserves s5 24 h5.1)
  have h7 : SafeInput rights s7 := safe_after rights s6 s7 h6 (or_at_preserves s6 32 h6.1)
  rw [suffix_shape]
  exact ⟨or_register_grant rights s, load_four_grant rights s1 h1,
    or_register_grant rights s2, or_at_grant rights s3 h3 8 (by decide),
    or_at_grant rights s4 h4 16 (by decide), or_at_grant rights s5 h5 24 (by decide),
    or_at_grant rights s6 h6 32 (by decide), or_at_grant rights s7 h7 40 (by decide), trivial⟩

theorem scan_linked_from_permissions {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j)) :
    ∃ events, LinkedReplay (wrapperFamily base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  let second := step scanHalfword first
  have firstLive : first.ms = none := (prefix_effect s live).2.2
  have firstInput : first.regs.get .rbx = s.regs.get .rbx := prefix_input s live
  have secondLive : second.ms = none := by
    change (step scanHalfword first).ms = none
    rw [halfword_effect first firstLive]
    exact firstLive
  have secondInput : second.regs.get .rbx = s.regs.get .rbx := by
    change (step scanHalfword first).regs.get .rbx = _
    rw [halfword_effect first firstLive]
    simp (config := {decide := true}) [Regs.get_set_ne, firstInput]
  have safe : SafeInput rights second := by
    refine ⟨secondLive, ?_⟩
    intro j bound
    rw [secondInput]
    exact input j bound
  exact scan_linked_with_input s pc image entry live input (scan_suffix_grants rights second safe)

theorem scan_linked_ethlib {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded x86Instructions base s)
    (entry : CodeAuthority x86Instructions base rights) (live : s.ms = none)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j)) :
    ∃ out events, LinkedReplay (wrapperFamily base) rights s events out ∧
      (out.regs.get .rax = 0#64 ↔
        EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
          (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView s.mem)
            (s.regs.get .rbx))) 1 = true) ∧ Scanned s out := by
  obtain ⟨events, run, _⟩ := scan_linked_from_permissions s pc image entry live input
  exact ⟨execute tailScan s, events, run, scanned_infinity_bytes s live, scan_tail s live⟩

private structure SameScan (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  input : a.regs.get .rbx = b.regs.get .rbx
  aliveA : a.ms = none
  aliveB : b.ms = none

private theorem pair_or_reg (a b : Cpu) (same : SameScan a b) :
    SameScan (step scanOrReg a) (step scanOrReg b) := by
  obtain ⟨ar, aliveA⟩ := or_register_preserves a same.aliveA
  obtain ⟨br, aliveB⟩ := or_register_preserves b same.aliveB
  refine ⟨?_, ar.trans (same.input.trans br.symm), aliveA, aliveB⟩
  rw [scanOrReg, step_or_reg_reg _ _ _ same.aliveA, step_or_reg_reg _ _ _ same.aliveB]
  simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, same.pc]

private theorem pair_load_four (a b : Cpu) (same : SameScan a b) :
    SameScan (step scanLoadFour a) (step scanLoadFour b) := by
  obtain ⟨ar, aliveA⟩ := load_four_preserves a same.aliveA
  obtain ⟨br, aliveB⟩ := load_four_preserves b same.aliveB
  refine ⟨?_, ar.trans (same.input.trans br.symm), aliveA, aliveB⟩
  rw [scanLoadFour, step_mov_reg_mem .d .rcx _ same.aliveA rfl,
    step_mov_reg_mem .d .rcx _ same.aliveB rfl]
  simp [Cpu.setRip, Cpu.setReg, same.pc]

private theorem pair_or_at (a b : Cpu) (same : SameScan a b) (offset : Nat) :
    SameScan (step (scanOrAt offset) a) (step (scanOrAt offset) b) := by
  obtain ⟨ar, aliveA⟩ := or_at_preserves a offset same.aliveA
  obtain ⟨br, aliveB⟩ := or_at_preserves b offset same.aliveB
  refine ⟨?_, ar.trans (same.input.trans br.symm), aliveA, aliveB⟩
  rw [scanOrAt, step_or_reg_op .q .rax false _ same.aliveA rfl,
    step_or_reg_op .q .rax false _ same.aliveB rfl]
  simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, same.pc]

private theorem suffix_observations_equal (a b : Cpu) (same : SameScan a b) :
    Crypto.BlsG1Neg.X86_64.observations scanSuffix a =
      Crypto.BlsG1Neg.X86_64.observations scanSuffix b := by
  let a1 := step scanOrReg a
  let b1 := step scanOrReg b
  have h1 : SameScan a1 b1 := pair_or_reg a b same
  let a2 := step scanLoadFour a1
  let b2 := step scanLoadFour b1
  have h2 : SameScan a2 b2 := pair_load_four a1 b1 h1
  let a3 := step scanOrReg a2
  let b3 := step scanOrReg b2
  have h3 : SameScan a3 b3 := pair_or_reg a2 b2 h2
  let a4 := step (scanOrAt 8) a3
  let b4 := step (scanOrAt 8) b3
  have h4 : SameScan a4 b4 := pair_or_at a3 b3 h3 8
  let a5 := step (scanOrAt 16) a4
  let b5 := step (scanOrAt 16) b4
  have h5 : SameScan a5 b5 := pair_or_at a4 b4 h4 16
  let a6 := step (scanOrAt 24) a5
  let b6 := step (scanOrAt 24) b5
  have h6 : SameScan a6 b6 := pair_or_at a5 b5 h5 24
  let a7 := step (scanOrAt 32) a6
  let b7 := step (scanOrAt 32) b6
  have h7 : SameScan a7 b7 := pair_or_at a6 b6 h6 32
  rw [suffix_shape]
  simp only [Crypto.BlsG1Neg.X86_64.observations]
  change
    (a.rip, scanOrReg, (Crypto.BlsFpNeg.X86_64.localAccesses a (scanOrReg)).getD []) ::
    (a1.rip, scanLoadFour, (Crypto.BlsFpNeg.X86_64.localAccesses a1 (scanLoadFour)).getD []) ::
    (a2.rip, scanOrReg, (Crypto.BlsFpNeg.X86_64.localAccesses a2 (scanOrReg)).getD []) ::
    (a3.rip, scanOrAt 8, (Crypto.BlsFpNeg.X86_64.localAccesses a3 (scanOrAt 8)).getD []) ::
    (a4.rip, scanOrAt 16, (Crypto.BlsFpNeg.X86_64.localAccesses a4 (scanOrAt 16)).getD []) ::
    (a5.rip, scanOrAt 24, (Crypto.BlsFpNeg.X86_64.localAccesses a5 (scanOrAt 24)).getD []) ::
    (a6.rip, scanOrAt 32, (Crypto.BlsFpNeg.X86_64.localAccesses a6 (scanOrAt 32)).getD []) ::
    (a7.rip, scanOrAt 40, (Crypto.BlsFpNeg.X86_64.localAccesses a7 (scanOrAt 40)).getD []) :: [] =
    (b.rip, scanOrReg, (Crypto.BlsFpNeg.X86_64.localAccesses b (scanOrReg)).getD []) ::
    (b1.rip, scanLoadFour, (Crypto.BlsFpNeg.X86_64.localAccesses b1 (scanLoadFour)).getD []) ::
    (b2.rip, scanOrReg, (Crypto.BlsFpNeg.X86_64.localAccesses b2 (scanOrReg)).getD []) ::
    (b3.rip, scanOrAt 8, (Crypto.BlsFpNeg.X86_64.localAccesses b3 (scanOrAt 8)).getD []) ::
    (b4.rip, scanOrAt 16, (Crypto.BlsFpNeg.X86_64.localAccesses b4 (scanOrAt 16)).getD []) ::
    (b5.rip, scanOrAt 24, (Crypto.BlsFpNeg.X86_64.localAccesses b5 (scanOrAt 24)).getD []) ::
    (b6.rip, scanOrAt 32, (Crypto.BlsFpNeg.X86_64.localAccesses b6 (scanOrAt 32)).getD []) ::
    (b7.rip, scanOrAt 40, (Crypto.BlsFpNeg.X86_64.localAccesses b7 (scanOrAt 40)).getD []) :: []
  simp [scanOrReg, scanLoadFour, scanOrAt, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, same.pc, same.input, h1.pc, h1.input, h2.pc, h2.input,
    h3.pc, h3.input, h4.pc, h4.input, h5.pc, h5.input, h6.pc, h6.input, h7.pc, h7.input]

private theorem paired_prefix (a b : Cpu) (same : SameScan a b) :
    SameScan (execute scanPrefix a) (execute scanPrefix b) := by
  have pa := prefix_effect a same.aliveA
  have pb := prefix_effect b same.aliveB
  exact ⟨by rw [pa.1, pb.1, same.pc],
    (prefix_input a same.aliveA).trans (same.input.trans (prefix_input b same.aliveB).symm),
    pa.2.2, pb.2.2⟩

private theorem paired_halfword (a b : Cpu) (same : SameScan a b) :
    SameScan (step scanHalfword a) (step scanHalfword b) := by
  rw [halfword_effect a same.aliveA, halfword_effect b same.aliveB]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, same.pc, same.input,
    same.aliveA, same.aliveB]

private theorem prefix_observations_equal (a b : Cpu) (same : SameScan a b) :
    Crypto.BlsG1Neg.X86_64.observations scanPrefix a =
      Crypto.BlsG1Neg.X86_64.observations scanPrefix b := by
  rw [prefix_shape]
  simp [Crypto.BlsG1Neg.X86_64.observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    Crypto.ChaCha20.X86_64.fromReg, same.pc, same.input]

theorem scan_observations_equal (a b : Cpu) (pc : a.rip = b.rip)
    (input : a.regs.get .rbx = b.regs.get .rbx) (aliveA : a.ms = none) (aliveB : b.ms = none) :
    Crypto.BlsG1Neg.X86_64.observations tailScan a =
      Crypto.BlsG1Neg.X86_64.observations tailScan b := by
  have same : SameScan a b := ⟨pc, input, aliveA, aliveB⟩
  have first := paired_prefix a b same
  have second := paired_halfword (execute scanPrefix a) (execute scanPrefix b) first
  have tail := suffix_observations_equal _ _ second
  rw [scan_partition, Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append,
    Crypto.BlsG1Neg.X86_64.observations_append]
  have single (s : Cpu) : execute [scanHalfword] s = step scanHalfword s := rfl
  simp only [Crypto.BlsG1Neg.X86_64.observations, halfword_observation, Option.getD_some,
    List.nil_append, Crypto.Poly1305.X86_64.execute_append, single,
    prefix_observations_equal a b same, first.pc, first.input, tail]

theorem paired_scan_linked {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j)) :
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events (execute tailScan a) ∧
      LinkedReplay (wrapperFamily base) rightsB b events (execute tailScan b) ∧
      Scanned a (execute tailScan a) ∧ Scanned b (execute tailScan b) := by
  obtain ⟨ea, runA, seenA⟩ := scan_linked_from_permissions a pcA imageA entryA aliveA inputA
  obtain ⟨eb, runB, seenB⟩ := scan_linked_from_permissions b pcB imageB entryB aliveB inputB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := seenA.trans ((scan_observations_equal a b samePc sameInput aliveA aliveB).trans seenB.symm)
  exact ⟨ea, runA, sameEvents.symm ▸ runB, scan_tail a aliveA, scan_tail b aliveB⟩

private def scanBeforeLast : List Instr := tailScan.take 9

private theorem scan_last_partition : tailScan = scanBeforeLast ++ [scanOrAt 40] := by decide +kernel

private theorem scan_last_active (s : Cpu) (live : s.ms = none) :
    (execute scanBeforeLast s).ms = none := by
  have result := (scan_tail s live).live
  rw [scan_last_partition, Crypto.Poly1305.X86_64.execute_append] at result
  change (step (scanOrAt 40) (execute scanBeforeLast s)).ms = none at result
  cases fault : (execute scanBeforeLast s).ms with
  | none => rfl
  | some err =>
    have halted : (execute scanBeforeLast s).stopped = true := by simp [Cpu.stopped, fault]
    rw [step, if_pos halted, fault] at result
    contradiction

theorem scan_zero_flag (s : Cpu) (live : s.ms = none) :
    Cc.ne.eval (execute tailScan s).flags = !((execute tailScan s).regs.get .rax == 0#64) := by
  let mid := execute scanBeforeLast s
  have active := scan_last_active s live
  rw [scan_last_partition, Crypto.Poly1305.X86_64.execute_append]
  change Cc.ne.eval (step (scanOrAt 40) mid).flags = !((step (scanOrAt 40) mid).regs.get .rax == 0#64)
  rw [scanOrAt, step_or_reg_op .q .rax false _ active rfl]
  simp [Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cc.eval,
    Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Value.writeView_q, Regs.get_set_same]

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem profile_scan_prefix_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x42 scanPrefix = true := by
  cases fast <;> decide +kernel

theorem profile_scan_suffix_checked (fast : Bool) :
    checkFragmentIn (profileWrapperBytes fast) 0x4a scanSuffix = true := by
  cases fast <;> decide +kernel

theorem profile_halfword_decode (fast : Bool) :
    decodeAt decodeChunk (profileWrapperBytes fast) 0x46 = some scanHalfword := by
  cases fast <;> decide +kernel

theorem profile_halfword_linked (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x46#64) (image : loaded (profileWrapperBytes fast) base s)
    (live : s.ms = none)
    (grants : PermittedAccesses rights s scanHalfword [⟨false, s.regs.get .rbx + 2#64, 2⟩]) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      [(s.rip, scanHalfword, [⟨false, s.regs.get .rbx + 2#64, 2⟩])] (step scanHalfword s) := by
  have fetched := fetch_loaded image pc (by decide : 0x46 < 2 ^ 64) (profile_halfword_decode fast)
  exact .step (r := ()) live fetched .halfword (halfword_observation s) grants (.nil _)

theorem profile_scan_linked (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights)
    (prefixGrants : DataGrants rights scanPrefix s)
    (prefixLive : (execute scanPrefix s).ms = none)
    (halfPc : (execute scanPrefix s).rip = base + 0x46#64)
    (halfImage : loaded (profileWrapperBytes fast) base (execute scanPrefix s))
    (halfGrants : PermittedAccesses rights (execute scanPrefix s) scanHalfword
      [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])
    (suffixPc : (step scanHalfword (execute scanPrefix s)).rip = base + 0x4a#64)
    (suffixImage : loaded (profileWrapperBytes fast) base (step scanHalfword (execute scanPrefix s)))
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s)))
    (suffixLive : (execute scanSuffix (step scanHalfword (execute scanPrefix s))).ms = none) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  obtain ⟨preEvents, preRun⟩ := wrapper_replay_image (profile_scan_prefix_checked fast) pc image entry prefixGrants prefixLive
  have middle := profile_halfword_linked fast (execute scanPrefix s) halfPc halfImage prefixLive halfGrants
  obtain ⟨postEvents, postRun⟩ := wrapper_replay_image (profile_scan_suffix_checked fast) suffixPc suffixImage entry suffixGrants suffixLive
  refine ⟨preEvents ++ [( (execute scanPrefix s).rip, scanHalfword,
    [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])] ++ postEvents, ?_, ?_⟩
  · rw [scan_partition, Crypto.Poly1305.X86_64.execute_append]
    rw [Crypto.Poly1305.X86_64.execute_append]
    simpa only [execute, List.foldl_cons, List.foldl_nil, List.append_assoc] using
      (profile_wrapper_linked preRun).append (middle.append (profile_wrapper_linked postRun))
  · rw [Crypto.BlsG1Neg.X86_64.replay_observes preRun, Crypto.BlsG1Neg.X86_64.replay_observes postRun]
    rw [scan_partition, Crypto.BlsG1Neg.X86_64.observations_append,
      Crypto.BlsG1Neg.X86_64.observations_append]
    simp [Crypto.BlsG1Neg.X86_64.observations, halfword_observation,
      execute, List.append_assoc]

theorem profile_scan_linked_of_entry (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (prefixGrants : DataGrants rights scanPrefix s)
    (halfGrants : PermittedAccesses rights (execute scanPrefix s) scanHalfword
      [⟨false, (execute scanPrefix s).regs.get .rbx + 2#64, 2⟩])
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s))) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  have prefixFacts := prefix_effect s live
  change first.rip = _ ∧ first.mem = s.mem ∧ first.ms = none at prefixFacts
  have halfPc : first.rip = base + 0x46#64 := by rw [prefixFacts.1, pc, BitVec.add_assoc]; rfl
  have halfImage : loaded (profileWrapperBytes fast) base first := by
    intro i bound
    change UInt8.ofBitVec (first.mem.read _) = _
    rw [prefixFacts.2.1]
    exact image i bound
  have halfEffect := halfword_effect first prefixFacts.2.2
  have suffixPc : (step scanHalfword first).rip = base + 0x4a#64 := by
    rw [halfEffect, halfPc, BitVec.add_assoc]; rfl
  have suffixImage : loaded (profileWrapperBytes fast) base (step scanHalfword first) := by
    rw [halfEffect]
    exact halfImage
  have suffixLive : (execute scanSuffix (step scanHalfword first)).ms = none := by
    have result := (scan_tail s live).live
    rw [scan_partition, Crypto.Poly1305.X86_64.execute_append,
      Crypto.Poly1305.X86_64.execute_append] at result
    exact result
  exact profile_scan_linked fast s pc image entry prefixGrants prefixFacts.2.2 halfPc halfImage halfGrants
    suffixPc suffixImage suffixGrants suffixLive

theorem profile_halfword_grants (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x46#64) (entry : CodeAuthority (profileWrapperBytes fast) base rights)
    (input : ∀ j < 2, canonical (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 j)) :
    PermittedAccesses rights s scanHalfword [⟨false, s.regs.get .rbx + 2#64, 2⟩] := by
  constructor
  · intro p hit
    obtain ⟨j, bound, rfl⟩ := hit
    change j < 4 at bound
    have limit : 0x46 + j < Crypto.Keccak256.byteLength (profileWrapperBytes fast) := by
      have total : 0x4a ≤ Crypto.Keccak256.byteLength (profileWrapperBytes fast) := by cases fast <;> decide +kernel
      omega
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.code (0x46 + j) limit
  · intro access member p hit
    have same : access = ⟨false, s.regs.get .rbx + 2#64, 2⟩ := List.mem_singleton.mp member
    subst access
    obtain ⟨j, bound, rfl⟩ := hit
    exact input j bound

theorem profile_scan_linked_with_input (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j))
    (suffixGrants : DataGrants rights scanSuffix (step scanHalfword (execute scanPrefix s))) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  have firstPc : first.rip = base + 0x46#64 := by
    have pos := (prefix_effect s live).1
    rw [pos, pc, BitVec.add_assoc]
    rfl
  have firstInput : first.regs.get .rbx = s.regs.get .rbx := prefix_input s live
  have halfRead (j : Nat) (bound : j < 2) :
      canonical (first.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) = true ∧
        rights.readable (first.regs.get .rbx + 2#64 + BitVec.ofNat 64 j) := by
    rw [firstInput, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact input (2 + j) (by omega)
  exact profile_scan_linked_of_entry fast s pc image entry live (scan_prefix_grants s rights input)
    (profile_halfword_grants fast first firstPc entry halfRead) suffixGrants

theorem profile_scan_linked_from_permissions (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x42#64) (image : loaded (profileWrapperBytes fast) base s)
    (entry : CodeAuthority (profileWrapperBytes fast) base rights) (live : s.ms = none)
    (input : ∀ j < 48, canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rbx + BitVec.ofNat 64 j)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rights s events (execute tailScan s) ∧
      events = Crypto.BlsG1Neg.X86_64.observations tailScan s := by
  let first := execute scanPrefix s
  let second := step scanHalfword first
  have firstLive : first.ms = none := (prefix_effect s live).2.2
  have firstInput : first.regs.get .rbx = s.regs.get .rbx := prefix_input s live
  have secondLive : second.ms = none := by
    change (step scanHalfword first).ms = none
    rw [halfword_effect first firstLive]
    exact firstLive
  have secondInput : second.regs.get .rbx = s.regs.get .rbx := by
    change (step scanHalfword first).regs.get .rbx = _
    rw [halfword_effect first firstLive]
    simp (config := {decide := true}) [Regs.get_set_ne, firstInput]
  have safe : SafeInput rights second := by
    refine ⟨secondLive, ?_⟩
    intro j bound
    rw [secondInput]
    exact input j bound
  exact profile_scan_linked_with_input fast s pc image entry live input (scan_suffix_grants rights second safe)

theorem profile_paired_scan_linked (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x42#64) (pcB : b.rip = base + 0x42#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (entryA : CodeAuthority (profileWrapperBytes fast) base rightsA) (entryB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none) (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (inputA : ∀ j < 48, canonical (a.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rbx + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rbx + BitVec.ofNat 64 j)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute tailScan a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute tailScan b) ∧
      Scanned a (execute tailScan a) ∧ Scanned b (execute tailScan b) ∧ events.length = tailScan.length := by
  obtain ⟨ea, runA, seenA⟩ := profile_scan_linked_from_permissions fast a pcA imageA entryA aliveA inputA
  obtain ⟨eb, runB, seenB⟩ := profile_scan_linked_from_permissions fast b pcB imageB entryB aliveB inputB
  have samePc : a.rip = b.rip := pcA.trans pcB.symm
  have sameEvents : ea = eb := seenA.trans ((scan_observations_equal a b samePc sameInput aliveA aliveB).trans seenB.symm)
  exact ⟨ea, runA, sameEvents.symm ▸ runB, scan_tail a aliveA, scan_tail b aliveB, (congrArg List.length seenA).trans (wrapper_observations_length _ _)⟩

end Crypto.BlsG1Uncompress.X86_64
