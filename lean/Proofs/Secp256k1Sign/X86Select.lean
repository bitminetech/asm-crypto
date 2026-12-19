import Proofs.Secp256k1Sign.X86Trace
import Proofs.Secp256k1Sign.X86Nonce

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Secp256k1.PublicKey (valid orderWords limbOr accept_limbs)
open ECDH.X86_64 (combine parentTrace observes trace_append)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

structure Selected (s t : Cpu) : Prop where
  words : limbs t = safeWords (limbs s)
  flag : t.regs.get .rbp = if valid (limbs s).value then 1 else 0
  pc : t.rip = s.rip + 73#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rbp →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem nonce_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    Selected s (execute nonce s) := by
  let a := execute compareModulus s
  let b := execute [carry] a
  let c := execute combine b
  let d := execute bindFlag c
  have cmp : Comparison s a := compare_effect s live
  have bm : Carried a b := carry_effect a cmp.live
  have co : ECDH.X86_64.Combined b c := ECDH.X86_64.combine_effect b bm.live
  have bd : Bound c d a.flags.cf :=
    bind_effect c co.live _ ((co.regs _ (by decide)).trans bm.mask)
  have same : limbs b = limbs s := by
    simp (config := {decide := true}) [limbs, bm.regs, cmp.saved]
  have wd : limbs d = limbs s := by
    rw [← same]
    simp (config := {decide := true}) [limbs, bd.regs, co.regs]
  have flag : d.regs.get .rbp = if valid (limbs s).value then 1 else 0 := by
    rw [bd.flag, cmp.borrow, table, co.zero, same, ← accept_limbs]
    rfl
  have last := replace_effect d bd.live _ flag
  simp only [nonce, execute_append]
  change Selected s (execute replaceZero d)
  refine ⟨?_, last.flag.trans flag, ?_, last.memory.trans (bd.memory.trans
    (co.memory.trans (bm.memory.trans cmp.memory))), ?_, last.live⟩
  · rw [last.words, wd]; rfl
  · rw [last.pc, bd.pc, co.pc, bm.pc, cmp.pc]
    simp [BitVec.add_assoc]
  · intro r ax cx dx bp i j k l
    rw [last.regs r ax dx i j k l, bd.regs r bp ax, co.regs r cx, bm.regs r bp, cmp.saved r ax]

private theorem nonce_tail_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace ([carry] ++ combine ++ bindFlag ++ replaceZero) s =
      parentTrace ([carry] ++ combine ++ bindFlag ++ replaceZero) t := by
  simp [carry, combine, bindFlag, replaceZero, parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.step, Cpu.stopped, liveS,
    liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    BitVec.add_assoc, Crypto.ChaCha20.X86_64.fromReg, pc]

theorem nonce_public {s t : Cpu} (pc : s.rip = t.rip)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace nonce s = parentTrace nonce t := by
  have a := compare_effect s liveS
  have b := compare_effect t liveT
  have same : (execute compareModulus s).rip = (execute compareModulus t).rip := by rw [a.pc,b.pc,pc]
  have shape : nonce = compareModulus ++ ([carry] ++ combine ++ bindFlag ++ replaceZero) := by
    simp only [nonce, List.append_assoc]
  rw [shape, trace_append _ _ s, trace_append _ _ t, compare_modulus_public pc base liveS liveT,
    nonce_tail_public same a.live b.live]

theorem decoded_operand (os : SignImage.X86_64.System) (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    (limbs (execute (span os 233 23) s)).value = (operand (limbs s).value).val := by
  rw [nonce_bytes, (nonce_effect s live table).words, safeWords_value]

end Crypto.Secp256k1.Sign.X86_64
