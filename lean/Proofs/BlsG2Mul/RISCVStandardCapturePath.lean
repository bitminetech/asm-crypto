import Proofs.BlsG2Mul.RISCVStandardPrologueGrants

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access Reg)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem reg_of_regs (a b : CPU) (same : a.regs = b.regs) (r : Reg) :
    a.reg r = b.reg r := by
  unfold CPU.reg
  rw [same]

def captured (s : CPU) := execute enterPointers (execute (span 0 14) s)

theorem capture_path (s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt s).bytes .main) ((imagesAt s).address .main) s)
    (writes : ∀ i < 13,
      (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    ∃ events, Replay (imagesAt s) s events (captured s) ∧
      (captured s).pc = s.pc + 70#64 ∧
      (captured s).reg 2#5 = s.reg 2#5 - 688#64 ∧
      (captured s).reg 9#5 = s.reg 12#5 ∧
      (captured s).reg 18#5 = s.reg 11#5 ∧
      (captured s).reg 20#5 = s.reg 10#5 ∧
      (captured s).reg 21#5 = s.pc + BitVec.ofInt 64 Crypto.BlsG2MulProfileImage.riscvInfinityDelta ∧
      (captured s).mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13 := by
  let mid := execute (span 0 14) s
  have path := prologue_replay s loaded executable (prologue_grants s writes)
  have eff : mid.regs = (s.put 2 (s.reg 2 - 688#64)).regs ∧
      mid.mem = writeWords s.mem (s.reg 2-112#64) (fun i => s.reg (frameSlot i).register) 13 ∧
      mid.pc = s.pc+56#64 := by
    dsimp only [mid]
    rw [prologue_image]
    exact prologue_effect s
  have pcMid : mid.pc = s.pc + 56#64 := eff.2.2
  have regs (r : Reg) : mid.reg r = (s.put 2 (s.reg 2 - 688#64)).reg r := by
    exact reg_of_regs mid (s.put 2 (s.reg 2 - 688#64)) eff.1 r
  have tail := pointers_replay s mid (path.keeps_code loaded) (path.keeps_exec executable) pcMid
  have pe := pointers_effect mid
  have lit := literal_address mid s.pc pcMid
  refine ⟨observations (span 0 14) s ++ observations enterPointers mid, path.append tail, ?_,
    ?_, ?_, ?_, ?_, lit, ?_⟩
  · change (execute enterPointers mid).pc = _
    rw [pe.2.2.2.2.2.2, pcMid, BitVec.add_assoc]
    rfl
  · change (execute enterPointers mid).reg 2#5 = _
    rw [pe.2.2.2.2.1, regs]
    simp [Crypto.RISCV64.reg_put]
  · change (execute enterPointers mid).reg 9#5 = _
    rw [pe.1, regs]
    simp [Crypto.RISCV64.reg_put]
  · change (execute enterPointers mid).reg 18#5 = _
    rw [pe.2.2.1, regs]
    simp [Crypto.RISCV64.reg_put]
  · change (execute enterPointers mid).reg 20#5 = _
    rw [pe.2.1, regs]
    simp [Crypto.RISCV64.reg_put]
  · change (execute enterPointers mid).mem = _
    exact pe.2.2.2.2.2.1.trans eff.2.1

#print axioms capture_path
end Crypto.BlsG2Mul.Standard.RISCV64
