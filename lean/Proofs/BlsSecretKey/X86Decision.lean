import Proofs.BlsSecretKey.X86LimbChain
import Proofs.BlsSecretKey.X86Test

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (subLimbs)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Bls (Fr)

def validKey (s : Cpu) : Prop :=
  let n := keyValue (digestAt (byteView s.mem) (s.regs.get .rdi))
  n ≠ 0 ∧ n < Fr.modulus

instance (s : Cpu) : Decidable (validKey s) := inferInstanceAs (Decidable (_ ≠ 0 ∧ _ < Fr.modulus))

def prefixCode : List Instr := loadKey ++ combine ++ compare ++ test

structure Decision (s out : Cpu) : Prop where
  position : out.rip = s.rip + if validKey s then 0x54#64 else 0x69#64
  memory : out.mem = s.mem
  live : out.ms = none
  words : keyRegisters out = digestWords (byteView s.mem) (s.regs.get .rdi)
  kept : ∀ r ∉ ([.rax, .rcx, .rdx, .r8, .r9, .r10] : List GPR), out.regs.get r = s.regs.get r

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4200000 in
private theorem combine_reg (s : Cpu) (live : s.ms = none) (r : GPR) (outside : r ≠ .r9) :
    (execute combine s).regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [combine, execute, move_effect, or_word_effect, live,
    Regs.get_set_ne, Ne.symm outside]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem decision (s : Cpu) (live : s.ms = none) (linked : poolWords s s.rip = modulusWords)
    (target : canonical (s.rip + 0x69#64) = true) : Decision s (execute prefixCode s) := by
  let a := execute loadKey s
  let b := execute combine a
  let c := execute compare b
  let t := execute test c
  have load := loaded_key s live
  have aLive : a.ms = none := load.live.trans live
  have combined := combine_effect a aLive
  obtain ⟨maskB, wordsB, memB, pcB, liveB⟩ := combined
  change b.rip = _ at pcB
  have position : b.rip = s.rip + 0x27#64 := by rw [pcB, load.pc, BitVec.add_assoc]; rfl
  have compare := compared b s.rip position liveB
  have cPC : c.rip = s.rip + 0x4c#64 := compare.pc
  have canonicalTarget : canonical (c.rip + 29#64) = true := by
    rw [cPC, BitVec.add_assoc]
    exact target
  have branch := branch_effect c compare.live canonicalTarget
  have pool : poolWords b s.rip = modulusWords := by
    change b.mem = a.mem at memB
    unfold poolWords at linked ⊢
    rwa [memB, load.memory]
  have words : keyRegisters b = digestWords (byteView s.mem) (s.regs.get .rdi) := wordsB.trans load.words
  have masking : c.regs.get .r9 = anyWord (digestWords (byteView s.mem) (s.regs.get .rdi)) :=
    (compare.kept .r9 (by decide)).trans (maskB.trans (congrArg anyWord load.words))
  have ok : accepts c ↔ validKey s := by
    rw [accepts, compare.carry, pool, words, masking, and_comm]
    exact check_key _ _
  have fromCompare (r : GPR) (distinct : r ≠ .r10) : t.regs.get r = b.regs.get r := by
    change (execute test c).regs.get r = _
    rw [branch.registers]
    exact (Regs.get_set_ne _ _ _ _ distinct.symm).trans (compare.kept r distinct)
  simp only [prefixCode, execute_append]
  change Decision s t
  refine ⟨?_, branch.memory.trans (compare.memory.trans (memB.trans load.memory)), branch.live, ?_, ?_⟩
  · rw [branch.position, cPC]
    by_cases h : validKey s
    · rw [if_pos (ok.mpr h), if_pos h, BitVec.add_assoc]
      rfl
    · rw [if_neg (fun accepts => h (ok.mp accepts)), if_neg h, BitVec.add_assoc]
      rfl
  · have restored : keyRegisters t = keyRegisters b := by
      simp only [keyRegisters, fromCompare .rax (by decide), fromCompare .rcx (by decide),
        fromCompare .rdx (by decide), fromCompare .r8 (by decide)]
    exact restored.trans words
  · intro r outside
    have saved : r ∉ ([.rax, .rcx, .rdx, .r8] : List GPR) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside ⊢
      exact ⟨outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1⟩
    have scratch : r ≠ .r9 ∧ r ≠ .r10 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
      exact outside.2.2.2.2
    exact (fromCompare r scratch.2).trans ((combine_reg a aLive r scratch.1).trans (load.kept r saved))

end Crypto.BlsSecretKey.X86_64
