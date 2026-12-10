import Proofs.BlsFpPow.X86StandardLeadingScan

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (setCounter)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def beginScan (s : Cpu) : Cpu := step (setCounter 95#64) s

private theorem scan_count (s : Cpu) (live : s.ms = none) :
    beginScan s = {s with regs := s.regs.set .r12 95#64, rip := s.rip + 6#64} := by
  rw [beginScan, setCounter, step_mov_reg_imm _ _ _ live]
  rfl

set_option maxRecDepth 16000 in
theorem start_scan_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (table : TableAt c s 16)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (publicEvents [setCounter 95#64] s) (beginScan s) ∧
      TableFrame c (beginScan s) ∧ (beginScan s).rip = base + 224#64 ∧
      (beginScan s).regs.get .r12 = BitVec.ofNat 64 95 ∧ (beginScan s).mem = s.mem := by
  have pc : s.rip = base + BitVec.ofNat 64 218 := by simpa using table.pc
  have start := scan_count s table.frame.active
  have nextPC : (beginScan s).rip = base + 224#64 := by
    rw [start, pc]
    change base + 218#64 + 6#64 = _
    rw [BitVec.add_assoc]
    rfl
  have nextCount : (beginScan s).regs.get .r12 = BitVec.ofNat 64 95 := by
    rw [start, Regs.get_set_same]
  have first : TableFrame c (beginScan s) := by
    rw [start]
    refine ⟨?_, table.frame.active, ?_, ?_, table.frame.external, table.frame.saved⟩
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rsp)]
      exact table.frame.stack
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rbx)]
      exact table.frame.output
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rbp)]
      exact table.frame.exponent
  have grant : DataGrants c.authority [setCounter 95#64] s := ⟨⟨[], rfl, by simp⟩, trivial⟩
  have fetched : checkedFragment accelerated 218 [setCounter 95#64] = true := (table_sites accelerated).2.2.2
  have setup := replay_fragment_events fetched pc code c.wrapperRights grant first.active
  have initialMemory : (beginScan s).mem = s.mem := by rw [start]
  exact ⟨setup, first, nextPC, nextCount, initialMemory⟩

set_option maxRecDepth 16000 in
theorem scan_from_table {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (table : TableAt c s 16)
    (code : loaded (instructions accelerated) base s) :
    ∃ out events, WrapperReplay accelerated base c.authority s events out ∧ ScanResult c s out 96 := by
  obtain ⟨setup, first, nextPC, nextCount, initialMemory⟩ := start_scan_exact c table code
  obtain ⟨out, _, path, result⟩ := scan_leading c (beginScan s) 95 (by decide) first nextPC nextCount
    (setup.keeps_code c.wrapperRights code)
  exact ⟨out, _, setup.append path,
    ⟨result.frame, result.pc, result.index, result.digit, result.memory.trans initialMemory⟩⟩

end Crypto.BlsFpPow.X86_64.Standard
