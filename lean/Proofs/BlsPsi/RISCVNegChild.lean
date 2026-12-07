import Proofs.BlsPsi.RISCVInvocation
import Proofs.BlsFp2Neg.RISCVLeaf

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.RISCV64 (memoryWords writeResult)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants align_link)

namespace Neg
export Crypto.BlsFp2Neg.RISCV64.Coefficient (code CallGrants SamePublic tableAddr checked_image call_grants sail_image public_trace)
end Neg

structure NegEntry (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  mapping : Loaded BlsFpNeg.riscvInstructions base s.mem
  text : CodeGrants BlsFpNeg.riscvInstructions base s
  grants : Neg.CallGrants s
  table : memoryWords s (Neg.tableAddr s.pc) = modulusWords
  canonical : (memoryWords s (s.reg 11)).value < modulus
  output : (⟨s.reg 10,48⟩ : Region).Valid
  pool : (⟨Neg.tableAddr s.pc,48⟩ : Region).Valid
  separate : (⟨s.reg 10,48⟩ : Region).Disjoint ⟨Neg.tableAddr s.pc,48⟩
  alignedReturn : (s.reg 1).toNat % 2 = 0

def negated (s : CPU) := runDecoded Neg.code s

structure NegEffect (s out : CPU) : Prop where
  memory : out.mem = writeResult s.mem (s.reg 10) (negateWords (memoryWords s (s.reg 11)))
  ret : out.pc = s.reg 1
  value : BlsFpNeg.Result (memoryWords s (s.reg 11)).bytes (negateWords (memoryWords s (s.reg 11))).bytes
  kept : ∀ r : Reg, r ∉ BlsFpNeg.RISCV64.localClobbers → out.reg r = s.reg r

theorem neg_effect {base : Addr} {s : CPU} (c : NegEntry base s) : NegEffect s (negated s) := by
  have serial := BlsFpNeg.RISCV64.serial s c.table c.canonical c.output c.pool c.separate
  have aligned := align_link _ c.alignedReturn
  rw [negated,run_core]
  exact ⟨serial.1,serial.2.1.trans aligned,serial.2.2,BlsFpNeg.RISCV64.native_registers s⟩

theorem negate_pair {base : Addr} {s t : CPU} (l : NegEntry base s) (r : NegEntry base t) (same : Neg.SamePublic s t) :
    ∃ events, Replay BlsFpNeg.riscvInstructions base s events (negated s) ∧
      Replay BlsFpNeg.riscvInstructions base t events (negated t) ∧
      NegEffect s (negated s) ∧ NegEffect t (negated t) := by
  have a := fragment_replay Neg.checked_image (by simpa using l.pc) l.mapping l.text (Neg.call_grants l.grants)
  have b := fragment_replay Neg.checked_image (by simpa using r.pc) r.mapping r.text (Neg.call_grants r.grants)
  rw [← Neg.public_trace same] at b
  exact ⟨observations Neg.code s,a,b,neg_effect l,neg_effect r⟩

end Crypto.BlsPsi.RISCV64
