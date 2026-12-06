import Proofs.Ed25519PublicKey.X86SHAFinalSuffixAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.SHA512Block.X86_64

structure SHACompressorArgsView (s out : Cpu) : Prop where
  context : out.regs.get .rdi = s.regs.get .rbx
  buffer : out.regs.get .rsi = s.regs.get .r12
  blocks : out.regs.get .rdx = 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 11#64
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem shaCompressorArgs_effect (s : Cpu) (live : s.ms = none) :
    SHACompressorArgsView s (run finalCompressArgs s) := by
  simp only [finalCompressArgs, run, List.foldl_cons, List.foldl_nil]
  change SHACompressorArgsView s (step ⟨.mov .d (.reg .rdx) (.imm 1#64), 5⟩
    (step (Crypto.Poly1305.X86_64.move .rsi .r12) (step (Crypto.Poly1305.X86_64.move .rdi .rbx) s)))
  rw [move_effect _ .rdi .rbx live, move_effect _ .rsi .r12 (by exact live)]
  constructor <;>
    simp (config := {decide := true}) [step, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, live]

set_option maxRecDepth 8192 in
theorem seedSHACompressorArgs_fromMemory {base auth s} (entry : SHAFinalPaddingExit base auth s) :
    FinalAccess base auth (run finalLengthCode (run finalOnlyOneBlock s)) finalCompressArgs := by
  let start := run finalOnlyOneBlock s
  let ready := run finalLengthCode start
  have guard := seedSHAFinalGuard_fromMemory entry
  have length := seedSHAFinalLength_fromMemory entry
  have target : canonical (s.rip + 50#64) = true := by
    rw [entry.pc, BitVec.add_assoc]
    exact (entry.code.code 109 (by decide +kernel)).1
  have g := shaFinalBlockGuard_effect s entry.live entry.count target
  have count : start.mem.readSize .q (start.regs.get .rbx + 64#64) = 32#64 := by
    rw [show start.mem = _ from g.memory, show start.regs = _ from g.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact entry.count
  have before := finalLengthRead_effect start g.live count
  have after := finalLengthStore_effect (finalLengthReady start) before.live
  have split : ready = finalLengthDone start := by
    unfold ready finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have pc : ready.rip = base + 140#64 := by
    rw [split, show (finalLengthDone start).rip = _ from after.pc,
      before.pc, show start.rip = _ from g.pc, entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have live : ready.ms = none := by rw [split]; exact after.live
  have text := fragment_keepsText length entry.code (fragment_keepsText guard entry.code entry.text)
  have data : observedDataGrants auth finalCompressArgs ready :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact fragmentPlacement_fromText (off := 140) (by decide +kernel) pc text entry.code data
    (shaCompressorArgs_effect ready live).live

end Crypto.Ed25519.PublicKey.X86_64
