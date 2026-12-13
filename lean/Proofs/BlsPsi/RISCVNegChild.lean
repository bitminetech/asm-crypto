import Proofs.BlsPsi.RISCVInvocation
import Proofs.BlsFpNeg.RISCV64StandardEqual

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.RISCV64 (memoryWords writeResult)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants align_link)

namespace Neg
export Crypto.BlsFpNeg.RISCV64.Standard.Actual (checked_image sail_image)
abbrev code := Crypto.BlsFpNeg.RISCV64.Standard.Actual.genericCode
abbrev CallGrants := Crypto.BlsFpNeg.RISCV64.Standard.Actual.EntryGrants
abbrev SamePublic := Crypto.BlsFpNeg.RISCV64.Standard.Actual.EntryPublic
abbrev tableAddr := Crypto.BlsFpNeg.RISCV64.Standard.Actual.entryConstantAddr
abbrev call_grants := @Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_grants
abbrev public_trace := @Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_public
end Neg

structure NegEntry (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  mapping : Loaded BlsFpNeg.StandardImage.riscvInstructions base s.mem
  text : CodeGrants BlsFpNeg.StandardImage.riscvInstructions base s
  grants : Neg.CallGrants s
  table : memoryWords s (Neg.tableAddr s.pc) = modulusWords
  canonical : (memoryWords s (s.reg 10)).value < modulus
  output : (⟨s.reg 11,48⟩ : Region).Valid
  pool : (⟨Neg.tableAddr s.pc,48⟩ : Region).Valid
  separate : (⟨s.reg 11,48⟩ : Region).Disjoint ⟨Neg.tableAddr s.pc,48⟩
  alignedReturn : (s.reg 1).toNat % 2 = 0

def negClobbers : List Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

def negated (s : CPU) := runDecoded Neg.code s

structure NegEffect (s out : CPU) : Prop where
  memory : out.mem = writeResult s.mem (s.reg 11) (negateWords (memoryWords s (s.reg 10)))
  ret : out.pc = s.reg 1
  value : BlsFpNeg.Result (memoryWords s (s.reg 10)).bytes (negateWords (memoryWords s (s.reg 10))).bytes
  kept : ∀ r : Reg, r ∉ negClobbers → out.reg r = s.reg r

open Crypto.BlsFpNeg.RISCV64.Standard (prefix_effect entryMoves riscvModulusOffset)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (entryConstantAddr entry_serial generic_effect fullCode)

theorem neg_effect {base : Addr} {s : CPU} (c : NegEntry base s) : NegEffect s (negated s) := by
  have args := prefix_effect s
  have table : (Crypto.Poly1305.RISCV64.execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset =
      Neg.tableAddr s.pc := by
    simp [args.2.2.2.2.2, Neg.tableAddr, entryConstantAddr, riscvModulusOffset,
      Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, BitVec.add_assoc]
  have serial := entry_serial s (by simpa only [table, memoryWords, args.2.2.2.2.1] using c.table)
    c.canonical (by rw [args.1]; exact c.output) (by rw [table]; exact c.pool)
    (by rw [table, args.1]; exact c.separate)
  have decoded : negated s = Crypto.Poly1305.RISCV64.execute fullCode s := generic_effect s
  refine ⟨decoded.symm ▸ serial.1, decoded.symm ▸ serial.2.1.trans (align_link _ c.alignedReturn),
    BlsFpNeg.negateWords_reference _ c.canonical, ?_⟩
  intro r kept
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op member target
  have checked : Neg.code.all (fun op => op.registerTarget.all negClobbers.contains) = true := by
    decide +kernel
  have included := List.all_eq_true.mp checked op member
  rw [target, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

theorem negate_pair {base : Addr} {s t : CPU} (l : NegEntry base s) (r : NegEntry base t) (same : Neg.SamePublic s t) :
    ∃ events, Replay BlsFpNeg.StandardImage.riscvInstructions base s events (negated s) ∧
      Replay BlsFpNeg.StandardImage.riscvInstructions base t events (negated t) ∧
      NegEffect s (negated s) ∧ NegEffect t (negated t) := by
  have a := fragment_replay Neg.checked_image (by simpa using l.pc) l.mapping l.text (Neg.call_grants l.grants)
  have b := fragment_replay Neg.checked_image (by simpa using r.pc) r.mapping r.text (Neg.call_grants r.grants)
  rw [← Neg.public_trace same] at b
  exact ⟨observations Neg.code s,a,b,neg_effect l,neg_effect r⟩

end Crypto.BlsPsi.RISCV64
