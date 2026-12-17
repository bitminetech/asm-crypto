import Proofs.BlsG2Uncompress.X86Entered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

theorem link_words (m : Mem) (sp ret : Val) (off : Nat) (fits : off ≤ 360) :
    readWords (byteView (m.writeSize .q (sp - 8#64) ret)) (sp + BitVec.ofNat 64 off) =
      readWords (byteView m) (sp + BitVec.ofNat 64 off) := by
  rw [byteView_write64]
  have word (i : Fin 6) :
      ((byteView m).write64 (sp - 8#64) ret).read64
        (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) =
      (byteView m).read64 (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply Crypto.ARM64.Imported.write64_cells_outside
    have delta (x : Val) : sp + x - (sp - 8#64) = x + 8#64 := by bv_omega
    rw [BitVec.add_assoc, BitVec.add_assoc, delta, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    have := i.isLt
    have := j.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  have e := word 4
  have f := word 5
  simp [readWords] at a b c d e f ⊢
  exact ⟨a,b,c,d,e,f⟩

theorem Entered.link {site : CallSite} (e : Entered fast base site s t) :
    t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 5) := by
  rw [e.stack, e.memory, Crypto.X86_64.read64_write64]

theorem Entered.words {site : CallSite} (e : Entered fast base site s t) (off : Nat)
    (fits : off ≤ 360) :
    readWords (byteView t.mem) (s.regs.get .rsp + BitVec.ofNat 64 off) =
      readWords (byteView s.mem) (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  rw [e.memory, link_words _ _ _ off fits]

theorem Entered.high (e : Entered fast base .parseHigh s t) (m : MaskedInput base a s) :
    (readWords (byteView t.mem) (t.regs.get .rdi)).bytes = highBytes (inputBytes a) ∧
      (readWords (byteView t.mem) (s.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes a) := by
  rw [e.first]
  exact ⟨(congrArg (·.bytes) (e.words 288 (by decide))).trans m.high,
    (congrArg (·.bytes) (e.words 336 (by decide))).trans m.low⟩

theorem Entered.low (e : Entered fast base .parseLow s t)
    (input : (readWords (byteView s.mem) (s.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes a)) :
    (readWords (byteView t.mem) (t.regs.get .rdi)).bytes = lowBytes (inputBytes a) := by
  rw [e.first]
  exact (congrArg (·.bytes) (e.words 336 (by decide))).trans input

#print axioms link_words
#print axioms Entered.link
#print axioms Entered.words
#print axioms Entered.high
#print axioms Entered.low

end Crypto.BlsG2Uncompress.X86_64
